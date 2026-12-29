import Theoretical.Foundations.GameRepair.RecoveryExtend

/-! # A quadratic bound that remains valid up to the clique threshold -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I : Type} {d m n b : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D P Q : Square d}

theorem wide_step (ht : 1 ≤ t) (hz : 0 ≤ z) (hs : t*z < 1) :
    z < 1 ∧ 0 ≤ z/(1-z) ∧ (t-1)*(z/(1-z)) < 1 := by
  have hu : z < 1 := by nlinarith
  have hp := sub_pos.mpr hu
  refine ⟨hu,div_nonneg hz hp.le,?_⟩
  rw [← mul_div_assoc,div_lt_one hp]
  linarith

theorem quadratic_step (ht : 1 ≤ t) (hz : 0 ≤ z) (hs : t*z < 1) :
    z^2 + (2*(t-1)^2-(t-1))*(z/(1-z))^2 ≤ (2*t^2-t)*z^2 := by
  have hp := sub_pos.mpr (wide_step ht hz hs).1
  have hu : t-1 ≤ t*(1-z) := by linarith
  have hc : 0 ≤ 2*t^2-t-1 := by nlinarith
  have hm : 2*(t-1)^2-(t-1) ≤ (2*t^2-t-1)*(1-z)^2 := by
    apply le_of_mul_le_mul_right _ (by nlinarith : 0 < t^2)
    calc
      _ ≤ (2*t^2-t-1)*(t-1)^2 := by nlinarith
      _ ≤ (2*t^2-t-1)*(t*(1-z))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hu _) hc
      _ = _ := by ring
  rw [div_pow,← mul_div_assoc,← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right hm (sq_nonneg z)).trans_eq (by ring)

end BoundaryDomains.Saturation
