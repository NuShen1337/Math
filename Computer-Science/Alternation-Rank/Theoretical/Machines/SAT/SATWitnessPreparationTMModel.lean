import Theoretical.Machines.SAT.SATQueryCertificateModel

namespace NPOracle.SATWitnessPreparationTM

open Turing ThresholdEncoding

inductive Stack where
  | query | witness | remaining | wire | backward | output
  deriving DecidableEq

instance : Fintype Stack := Fintype.ofList [.query,.witness,.remaining,.wire,.backward,.output]
  (by intro k; cases k <;> simp)

abbrev Alphabet : Stack → Type
  | .remaining | .wire => Unit
  | _ => Bool

inductive Label where
  | width | witness | wire | formula | reverse
  deriving DecidableEq

instance : Fintype Label := Fintype.ofList [.width,.witness,.wire,.formula,.reverse]
  (by intro k; cases k <;> simp)

structure Register where
  bit : Option Bool := none
  valid : Bool := false
  deriving Fintype

abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register

def jump (l : Label) : Code := .load (fun _ => {}) (.goto fun _ => l)
def emit (b : Bool) (code : Code) : Code := .push .backward (fun _ => b) code
def reject : Code := .load (fun _ => {}) .halt

def instructions : Label → Code
  | .width => .pop .query (fun _ b => { bit := b })
      (.branch (·.bit == some true)
        (.push .remaining (fun _ => ()) (.push .wire (fun _ => ()) (emit true (jump .width))))
        (.branch (·.bit == some false) (emit false (jump .witness)) reject))
  | .witness => .pop .remaining (fun _ u => { bit := some u.isSome })
      (.branch (·.bit == some true)
        (.pop .witness (fun _ b => { bit := b })
          (.branch (·.bit.isSome) (.push .backward (fun r => r.bit.getD false) (jump .witness)) reject))
        (.peek .witness (fun _ b => { bit := b })
          (.branch (·.bit.isSome) reject (emit true (emit false (jump .wire))))))
  | .wire => .pop .wire (fun _ u => { bit := some u.isSome })
      (.branch (·.bit == some true) (emit true (jump .wire)) (emit false (jump .formula)))
  | .formula => .pop .query (fun _ b => { bit := b })
      (.branch (·.bit.isSome) (.push .backward (fun r => r.bit.getD false) (jump .formula)) (jump .reverse))
  | .reverse => .pop .backward (fun _ b => { bit := b })
      (.branch (·.bit.isSome) (.push .output (fun r => r.bit.getD false) (jump .reverse))
        (.load (fun _ => { valid := true }) .halt))

def machine : FinTM2 where
  K := Stack
  k₀ := .query
  k₁ := .output
  Γ := Alphabet
  Λ := Label
  main := .width
  σ := Register
  initialState := {}
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

structure Tapes where
  query : List Bool := []
  witness : List Bool := []
  remaining : List Unit := []
  wire : List Unit := []
  backward : List Bool := []
  output : List Bool := []

def config (l : Option Label) (r : Register) (s : Tapes) : Cfg := ⟨l,r,fun
  | .query => s.query
  | .witness => s.witness
  | .remaining => s.remaining
  | .wire => s.wire
  | .backward => s.backward
  | .output => s.output⟩

def ready (l : Label) (s : Tapes) : Cfg := config (some l) {} s
def start (word witness : List Bool) : Cfg := ready .width { query := word, witness := witness }
def final (output : List Bool) : Cfg := config none { valid := true } { output := output }

def assembled (n : Nat) (witness formula : List Bool) : List Bool :=
  unary n ++ witness ++ unary 1 ++ unary n ++ formula

def preparationClock (n : Nat) (formulaLength : Nat) : Nat := 6*n+2*formulaLength+9

end NPOracle.SATWitnessPreparationTM
