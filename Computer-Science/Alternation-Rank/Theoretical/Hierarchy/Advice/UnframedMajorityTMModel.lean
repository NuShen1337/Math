import Theoretical.Hierarchy.Advice.StrictMajorityTMModel

namespace NPOracle.UnframedMajorityTM

open Turing

inductive Stack where
  | input | positives | negatives | answer
  deriving DecidableEq

instance : Fintype Stack := Fintype.ofList [.input, .positives, .negatives, .answer] (by intro s; cases s <;> simp)

inductive Label where
  | scan | clear
  deriving DecidableEq

instance : Fintype Label := Fintype.ofList [.scan, .clear] (by intro l; cases l <;> simp)

abbrev Alphabet := fun _ : Stack => Bool
abbrev Register := Bool × Option Bool
abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register

def jump (l : Label) : Code := .load (fun value => (value.1, none)) (.goto fun _ => l)

def popToken (s : Stack) (next : Code) : Code := .pop s (fun reg token => (reg.1, token)) next

def cancelOrRecord (opposite same : Stack) : Code :=
  popToken opposite (.branch (fun reg => reg.2.isSome) (jump .scan) (.push same (fun _ => true) (jump .scan)))

def instructions : Label → Code
  | .scan => popToken .input (.branch (fun reg => reg.2 == some true) (cancelOrRecord .negatives .positives)
      (.branch (fun reg => reg.2 == some false) (cancelOrRecord .positives .negatives)
        (.peek .positives (fun _ top => (top.isSome, none)) (jump .clear))))
  | .clear => popToken .positives (.branch (fun reg => reg.2.isSome) (jump .clear)
      (popToken .negatives (.branch (fun reg => reg.2.isSome) (jump .clear)
        (.push .answer Prod.fst (.load (fun _ => (false, none)) .halt)))))

/-- Each true bit cancels one unmatched false bit if possible, otherwise
it records one unmatched true bit. False bits follow the opposite rule. -/
def machine : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .answer
  Γ := Alphabet
  Λ := Label
  main := .scan
  σ := Register
  initialState := (false, none)
  m := instructions

def config (label : Option Label) (flag : Bool) (source positives negatives answer : List Bool) : Cfg :=
  ⟨label, (flag, none), fun | .input => source | .positives => positives | .negatives => negatives | .answer => answer⟩

def output (input : List Bool) : List Bool := [decide (input.count false < input.count true)]

noncomputable def clock : Polynomial Nat := 2 * Polynomial.X + 2

end NPOracle.UnframedMajorityTM
