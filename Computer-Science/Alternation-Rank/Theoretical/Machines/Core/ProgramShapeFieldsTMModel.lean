import Theoretical.Machines.SAT.SATProgramWitnessModel

namespace NPOracle.ProgramShapeFieldsTM

open Turing SATQueryCertificate.ProgramRank

inductive Stack where
  | source | remaining | length | arity | savedArity | backward | output
  deriving DecidableEq

instance : Fintype Stack := Fintype.ofList [.source,.remaining,.length,.arity,.savedArity,.backward,.output]
  (by intro k; cases k <;> simp)

abbrev Alphabet : Stack → Type
  | .remaining | .length | .arity | .savedArity => Unit
  | _ => Bool

inductive Label where
  | next | length | skip | emitArity | restoreArity | suffix | reverse
  deriving DecidableEq

instance : Fintype Label := Fintype.ofList [.next,.length,.skip,.emitArity,.restoreArity,.suffix,.reverse]
  (by intro k; cases k <;> simp)

structure Register where
  bit : Option Bool := none
  marked : Bool := false
  okay : Bool := false
  deriving Fintype

abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Code := TM2.Stmt Alphabet Label Register

def jump (l : Label) : Code := .load (fun _ => {}) (.goto fun _ => l)
def reject : Code := .load (fun _ => {}) .halt
def pushBits : List Bool → Code → Code
  | [], tail => tail
  | b::bs, tail => .push .backward (fun _ => b) (pushBits bs tail)

def instructions : Label → Code
  | .next => .pop .remaining (fun _ u => {marked := u.isSome})
      (.branch (·.marked) (jump .length) (jump .suffix))
  | .length => .pop .source (fun _ b => {bit := b})
      (.branch (·.bit == some true) (.push .length (fun _ => ()) (jump .length))
        (.branch (·.bit == some false) (jump .skip) reject))
  | .skip => .pop .length (fun _ u => {marked := u.isSome})
      (.branch (·.marked) (.pop .source (fun _ b => {bit := b}) (.branch (·.bit.isSome) (jump .skip) reject))
        (pushBits [true,false] (jump .emitArity)))
  | .emitArity => .pop .arity (fun _ u => {marked := u.isSome})
      (.branch (·.marked) (.push .savedArity (fun _ => ()) (pushBits [true] (jump .emitArity)))
        (pushBits [false,false,false,true] (jump .restoreArity)))
  | .restoreArity => .pop .savedArity (fun _ u => {marked := u.isSome})
      (.branch (·.marked) (.push .arity (fun _ => ()) (jump .restoreArity))
        (.push .arity (fun _ => ()) (jump .next)))
  | .suffix => .pop .source (fun _ b => {bit := b})
      (.branch (·.bit.isSome) (.push .backward (fun r => r.bit.getD false) (jump .suffix)) (jump .reverse))
  | .reverse => .pop .backward (fun _ b => {bit := b})
      (.branch (·.bit.isSome) (.push .output (fun r => r.bit.getD false) (jump .reverse))
        (.load (fun _ => {okay := true}) .halt))

def machine : FinTM2 where
  K := Stack
  k₀ := .source
  k₁ := .output
  Γ := Alphabet
  Λ := Label
  main := .next
  σ := Register
  initialState := {}
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

structure Tapes where
  source : List Bool := []
  remaining : List Unit := []
  length : List Unit := []
  arity : List Unit := []
  savedArity : List Unit := []
  backward : List Bool := []
  output : List Bool := []

def bank (t : Tapes) : (k : Stack) → List (Alphabet k)
  | .source => t.source | .remaining => t.remaining | .length => t.length | .arity => t.arity
  | .savedArity => t.savedArity | .backward => t.backward | .output => t.output

def config (l : Option Label) (r : Register) (t : Tapes) : Cfg := ⟨l,r,bank t⟩
def ready (l : Label) (t : Tapes) : Cfg := config (some l) {} t

def start (n : Nat) (raw front : List Bool) : Cfg :=
  ready .next {source := raw, remaining := List.replicate n (), backward := front.reverse}

def final (n : Nat) (out : List Bool) : Cfg := config none {okay := true} {arity := List.replicate n (), output := out}

def trueFields (index count : Nat) : List Bool :=
  (List.range count).flatMap fun i => ActualRankEncoding.encodeCircuit (BooleanCircuit.constant (index+i) true)

def timeBound (n raw front : Nat) := 4*raw+12*(n+1)^2+front

end NPOracle.ProgramShapeFieldsTM
