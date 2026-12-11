import Theoretical.Machines.SAT.SATProgramRankModel

namespace NPOracle.SATProgramFrameTM

open Turing SATQueryCertificate.ProgramRank

inductive Stack where
  | source | index | count | history | backward | output
  deriving DecidableEq

instance : Fintype Stack := Fintype.ofList [.source,.index,.count,.history,.backward,.output]
  (by intro k; cases k <;> simp)

abbrev Alphabet : Stack → Type
  | .index | .count => Unit
  | _ => Bool

inductive Label where
  | choose | length (take : Bool) | program (take : Bool) | history | reverse
  deriving DecidableEq, Fintype

structure Register where
  bit : Option Bool := none
  okay : Bool := false
  deriving Fintype

abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Code := TM2.Stmt Alphabet Label Register

def jump (l : Label) : Code := .load (fun _ => {}) (.goto fun _ => l)
def reject : Code := .load (fun _ => {}) .halt
def emit (take : Bool) (f : Register → Bool) (next : Code) : Code :=
  if take then .push .backward f next else next

def instructions : Label → Code
  | .choose => .pop .index (fun _ u => { bit := some u.isSome })
      (.branch (·.bit == some true) (jump (.length false)) (jump (.length true)))
  | .length take => .pop .source (fun _ b => { bit := b })
      (.branch (·.bit == some true)
        (.push .count (fun _ => ()) (emit take (fun _ => true) (jump (.length take))))
        (.branch (·.bit == some false) (emit take (fun _ => false) (jump (.program take))) reject))
  | .program take => .pop .count (fun _ u => { bit := some u.isSome })
      (.branch (·.bit == some true)
        (.pop .source (fun _ b => { bit := b })
          (.branch (·.bit.isSome) (emit take (fun r => r.bit.getD false) (jump (.program take))) reject))
        (jump (if take then .history else .choose)))
  | .history => .pop .history (fun _ b => { bit := b })
      (.branch (·.bit.isSome) (emit true (fun r => r.bit.getD false) (jump .history)) (jump .reverse))
  | .reverse => .pop .backward (fun _ b => { bit := b })
      (.branch (·.bit.isSome) (.push .output (fun r => r.bit.getD false) (jump .reverse))
        (.load (fun _ => { okay := true }) .halt))

def machine : FinTM2 where
  K := Stack
  k₀ := .source
  k₁ := .output
  Γ := Alphabet
  Λ := Label
  main := .choose
  σ := Register
  initialState := {}
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

structure Tapes where
  source : List Bool := []
  index : List Unit := []
  count : List Unit := []
  history : List Bool := []
  backward : List Bool := []
  output : List Bool := []

def configuration (l : Option Label) (r : Register) (s : Tapes) : Cfg := ⟨l,r,fun
  | .source => s.source
  | .index => s.index
  | .count => s.count
  | .history => s.history
  | .backward => s.backward
  | .output => s.output⟩

def ready (l : Label) (s : Tapes) : Cfg := configuration (some l) {} s
def start (fields history : List Bool) (i : Nat) : Cfg :=
  ready .choose { source := fields, history := history, index := List.replicate i () }
def final (suffix frame : List Bool) : Cfg :=
  configuration none { okay := true } { source := suffix, output := frame }

def select : Nat → List Bool → Option (List Bool × List Bool)
  | 0, fields => readProgram fields
  | i+1, fields => do
    let (_, tail) ← readProgram fields
    select i tail

def timeBound (fields history : List Bool) : Nat :=
  3*fields.length+2*history.length+4

end NPOracle.SATProgramFrameTM
