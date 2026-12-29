import Paper.Foundations.PrintedCorrection.FrameRepair
import Theoretical.Foundations.PrintedCorrection.FrameBalance

/-! # The displayed weight absorbs the reader deficit on an explicit interval -/

noncomputable section
namespace BoundaryDomains.PrintedCorrection

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator

variable {k d n s : ℕ} {F : Coeff} {z : ℝ}

theorem open_interval (k : ℕ) {z : ℝ} (hz : z ≤ 1/(102680*((k:ℝ)+4)^2)) :
    ((k:ℝ)+4)*z < 1 ∧ 25670*(2*((k:ℝ)+4)^2*z) < 1 := by
  have hw : 0 < (k:ℝ)+4 := by positivity
  constructor
  · refine (mul_le_mul_of_nonneg_left hz hw.le).trans_lt ?_
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz (by positivity))
      (by positivity)).trans_lt ?_
    rw [← mul_div_assoc,← mul_div_assoc,div_lt_iff₀ (by positivity)]
    nlinarith [sq_pos_of_pos hw]

theorem positive_bound {P : Table (Site k) d} (h : Fits F tests z P)
    (hd : 0 < d) (hz : 0 ≤ z) (ht : z ≤ 1/(102680*((k:ℝ)+4)^2)) :
    score (P ∘ (label (n := weight (k+4)))) + 5*(loss P:ℝ)/d ≤
      (quota (k+4):ℝ) - 4/((k:ℝ)+4) := by
  obtain ⟨hw,hu⟩ := open_interval k ht
  have hh := score_bound h hz hw hd (weight_bound (k+4) (by omega)) (arm_bound h hz hw hu)
  rw [quota,show k+4-1 = k+3 by omega]
  push_cast
  exact hh

end BoundaryDomains.PrintedCorrection
