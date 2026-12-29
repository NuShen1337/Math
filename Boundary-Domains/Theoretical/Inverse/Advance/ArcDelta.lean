import Theoretical.Inverse.Profiles.RatioBound
import Theoretical.Inverse.Advance.StepBounds

/-! # Reciprocal slopes on two successive intervals -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem ratio_eq (hs : s ∈ Set.Icc (0:ℝ) 1) : L.ratio s*(1-s^L.δ) = 1-s := by
  rcases hs.2.eq_or_lt with h|h
  · simp [h]
  rw [ratio,ite_eq_right h.ne,div_mul_cancel₀ _ (sub_pos.mpr (L.pow_lt ⟨hs.1,h⟩)).ne']

theorem ratio_step (j : ℕ) :
    (93/100:ℝ)*L.ratio (L.orderAt j) ≤ L.ratio (L.orderAt (j+1)) := by
  have h := L.ratio_weighted (L.order_closed (j+1)) (L.order_closed j)
    (L.order_decreasing (Nat.le_succ j))
  apply le_of_mul_le_mul_left _ (L.order_mem j).1
  linarith only [h,mul_le_mul_of_nonneg_right (L.step_ratio j)
    (L.ratio_pos (L.order_closed j)).le]

theorem fraction_interval (j : ℕ) : (L.orderAt j)^L.δ ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Real.rpow_nonneg (L.order_closed j).1 _,Real.rpow_le_one (L.order_closed j).1
    (L.order_closed j).2 L.delta_pos.le⟩

theorem fraction_mono (j : ℕ) :
    (L.orderAt (j+1))^L.δ ≤ (L.orderAt j)^L.δ :=
  Real.rpow_le_rpow (L.order_closed (j+1)).1 (L.order_decreasing (Nat.le_succ j)) L.delta_pos.le

end BoundaryDomains.Clock.Curve
