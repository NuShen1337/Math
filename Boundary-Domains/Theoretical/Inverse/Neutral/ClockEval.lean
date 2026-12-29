import Statement.Inverse.Neutral.NeutralData
import Theoretical.Inverse.Shared.SharedEval
import Theoretical.Inverse.Shared.EffectBounds

/-! # Each test is one block of the unitary comparison -/

noncomputable section
namespace BoundaryDomains.Clock

open Matrix Finset Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n p q N : ℕ} {F : Coeff} {t : ℝ} {A B C D : Square d}

variable {X : Input d}

theorem step_cast (p : ℕ) : (stepRat p : ℂ) = (stepSize p : ℂ) := by
  simp [stepRat,stepSize]

theorem read_current (X : Input d) (p q : ℕ) :
    eval X (current p q) = reading p q (defect (X 0)) (defect (X 1)) := by
  simp only [current,eval,eval_defect,eval_power,Matrix.smul_mul,Matrix.one_mul,
    reading,Rat.cast_sub,Rat.cast_one,step_cast,← Complex.coe_smul,← Complex.ofReal_sub,
    ← Complex.ofReal_one]

theorem read_following (X : Input d) (p q : ℕ) :
    eval X (following p q) = nextReading p q (defect (X 0)) (defect (X 1)) := by
  rw [following,eval_difference,read_current,eval,eval,eval_power,eval_defect,eval,
    Matrix.smul_mul,Matrix.one_mul,nextReading]
  rw [← Complex.coe_smul (2*stepSize p)]
  simp [step_cast]

theorem read_coin (X : Input d) (b : Bool) :
    eval X (coinTerm b) = if b then diffPart (X 6) else sumPart (X 6) := by
  cases b <;> simp [coinTerm,eval,eval_difference,sumPart,diffPart]

theorem positive_defect (h : A ∈ unitary (Square d)) :
    0 ≤ defect A ∧ defect A ≤ 1 := by
  have hh := defect_effect h
  exact ⟨hh.1.nonneg,sub_nonneg.mp hh.2.nonneg⟩

end BoundaryDomains.Clock
