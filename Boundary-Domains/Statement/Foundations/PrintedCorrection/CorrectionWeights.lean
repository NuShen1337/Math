import Statement.Foundations.PrintedCorrection.CorrectionFrame

/-! # Five new questions per pair, with four copies removed from axis zero -/

section
namespace BoundaryDomains.PrintedCorrection

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator

variable {k d n s : ℕ} {F : Coeff} {z : ℝ}

def e (l : ℕ) := 2*l

def a (l : ℕ) := 2*(l-4)*e l

def b (l : ℕ) := 8*(2*e l+1)+2*a l

def u (l : ℕ) := 2*b l+a l

def K (l : ℕ) := 20*u l+5*a l

def weight (l : ℕ) := 4*(K l+e l)+5

def quota (l : ℕ) := weight l*(1+5*(l-1))

abbrev Copies (k n : ℕ) :=
  (Fin (n-4) ⊕ Arm k × Fin n) ⊕ (Arm k × Extra × Positions k × Fin n)

def label : Copies k n → Site k
  | .inl (.inl _) => .inl 0
  | .inl (.inr (j,_)) => .inl j.succ
  | .inr (j,p,i,_) => row j p.val i

def graph (k n : ℕ) : SimpleGraph (Copies k n) :=
  SimpleGraph.fromRel (Compiler.byOccurrence tests label)

set_option synthInstance.maxSize 2048 in
def edgeBit (v w : Copies k n) : Bool :=
  letI hd : DecidableRel (tests (k := k)) := fun _ _ => by
    unfold tests
    dsimp only
    infer_instance
  decide (v ≠ w ∧ (tests (label v) (label w) ∨ tests (label w) (label v)))

end BoundaryDomains.PrintedCorrection
