import Theoretical.Inverse.Advance.StepBounds

/-! # The first part of the error is paid by the decrease in the site -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem step_loss (j : ℕ) :
    (7/8:ℝ)*L.c*L.γ*L.gapFactor (L.orderAt j) ≤ L.orderAt j-L.orderAt (j+1) := by
  have ht := L.power_lower_tangent (L.order_mem (j+1)).1 (L.order_closed j).1
  have hx := (L.order_closed j).1
  have hn := Real.rpow_nonneg hx (1-L.δ)
  have hc := L.c_pos
  have hm := mul_le_mul (L.factor_step j) (L.drop_bounds j).1 (by positivity)
    (Real.rpow_nonneg (L.order_closed (j+1)).1 (1-L.δ))
  rw [L.factor_power (L.order_mem j).1]
  linarith only [ht,mul_le_mul_of_nonneg_left hm L.gamma_pos.le,
    mul_nonneg (mul_nonneg L.gamma_pos.le L.c_pos.le) (mul_nonneg hn hx)]

theorem first_payment (j : ℕ) :
    (100/93:ℝ)*((11/10:ℝ)*L.b*L.γ*L.gapFactor (L.orderAt j)) ≤
      (7/10:ℝ)*(L.orderAt j-L.orderAt (j+1)) := by
  have hh := L.step_loss j
  rw [c] at hh
  linarith only [hh,sub_nonneg.mpr (L.order_decreasing (Nat.le_succ j))]

end BoundaryDomains.Clock.Curve
