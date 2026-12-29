import Statement.Inverse.Estimates.LocalData

/-! # Unnormalized costs fit the same deficit in every comparison -/

noncomputable section
namespace BoundaryDomains.Gauge

open Matrix Bounds
open scoped Matrix Matrix.Norms.L2Operator

variable {d k c m n : ℕ} {z : ℝ}

theorem linear_weight (hd : 0 < d) (k c : ℕ) (z : ℝ) :
    (k:ℝ)*c ≤ weight .separate d z (c/d) k := by
  have he : (k:ℝ)^2 * c = weight .separate d z (c/d) k := by
    unfold weight fraction
    field_simp
  rw [← he]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (show k ≤ k^2 from by nlinarith)

theorem square_weight (hd : 0 < d) (hz : 0 ≤ z) (k c : ℕ) :
    (k:ℝ)^2 * (d*z^2+c) ≤ weight .frobenius d z (c/d) k := by
  have hr : (0:ℝ) ≤ (c:ℝ)/d := by positivity
  have hm : z^2+(c:ℝ)/d ≤ (z+Real.sqrt ((c:ℝ)/d))^2 := by
    nlinarith [Real.sq_sqrt hr,Real.sqrt_nonneg ((c:ℝ)/d)]
  calc
    _ = (d:ℝ)*k^2*(z^2+(c:ℝ)/d) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)

end BoundaryDomains.Gauge
