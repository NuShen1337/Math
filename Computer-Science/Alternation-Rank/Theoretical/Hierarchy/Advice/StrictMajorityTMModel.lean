import Theoretical.Machines.SAT.SATQueryCertificateModel

namespace NPOracle.StrictMajorityTM

open Turing

inductive Stack where
  | source | markers | answer
  deriving DecidableEq

instance : Fintype Stack := Fintype.ofList [.source, .markers, .answer] (by intro s; cases s <;> simp)

inductive Label where
  | header | scan | clear
  deriving DecidableEq

instance : Fintype Label := Fintype.ofList [.header, .scan, .clear] (by intro l; cases l <;> simp)

abbrev Alphabet := fun _ : Stack => Bool
abbrev Register := Bool × Option Bool
abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register

def reset (next : Label) : Code := .load (fun v => (v.1, none)) (.goto fun _ => next)

def popToken (s : Stack) (next : Code) : Code := .pop s (fun v token => (v.1, token)) next

def instructions : Label → Code
  | .header => popToken .source (.branch (fun v => v.2 == some true)
      (.push .markers (fun _ => true) (reset .header))
      (.branch (fun v => v.2 == some false) (reset .scan) (reset .clear)))
  | .scan => popToken .source (.branch (fun v => v.2 == some true)
      (popToken .markers (.load (fun v => (v.1 || v.2.isNone, none)) (.goto fun _ => .scan)))
      (.branch (fun v => v.2 == some false) (reset .scan) (reset .clear)))
  | .clear => popToken .markers (.branch (fun v => v.2.isSome)
      (reset .clear) (.push .answer Prod.fst (.load (fun _ => (false, none)) .halt)))

/-- A unary threshold followed by a stream of response bits. The machine
marks acceptance when a true response exhausts the available markers. -/
def machine : FinTM2 where
  K := Stack
  k₀ := .source
  k₁ := .answer
  Γ := Alphabet
  Λ := Label
  main := .header
  σ := Register
  initialState := (false, none)
  m := instructions

def config (label : Option Label) (flag : Bool) (source markers answer : List Bool) : Cfg :=
  ⟨label, (flag, none), fun | .source => source | .markers => markers | .answer => answer⟩

def output (input : List Bool) : List Bool :=
  match ThresholdEncoding.readUnary input with
  | none => [false]
  | some (k, responses) => [decide (k < responses.count true)]

noncomputable def clock : Polynomial Nat := 2 * Polynomial.X + 2

end NPOracle.StrictMajorityTM
