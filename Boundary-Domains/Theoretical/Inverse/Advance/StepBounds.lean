import Theoretical.Inverse.Advance.SmallStep

/-! # Successive sites retain at least ninety-three percent of their size -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem step_shrink (j : ℕ) :
    L.a*(L.orderAt j-L.orderAt (j+1)) ≤ L.γ*L.c*L.gapFactor (L.orderAt j) := by
  have hp := L.power_step_tangent (L.order_mem j).1 (L.order_closed (j+1)).1
  have hu := (L.drop_bounds j).2
  have hk := mul_nonneg L.gamma_pos.le (Real.rpow_nonneg (L.order_closed j).1 (1-L.δ))
  rw [L.factor_power (L.order_mem j).1]
  linarith only [mul_le_mul_of_nonneg_left hp L.a_pos.le,mul_le_mul_of_nonneg_left hu hk]

theorem step_ratio (j : ℕ) : (93/100:ℝ)*L.orderAt j ≤ L.orderAt (j+1) := by
  have hk := sub_nonneg.mpr (L.order_decreasing (Nat.le_succ j))
  have hh := L.step_shrink j
  have hv := (L.order_closed j).1
  have hg : L.gapFactor (L.orderAt j) ≤ L.orderAt j := by
    have ht := Real.rpow_le_rpow_of_exponent_ge' hv (L.order_closed j).2 zero_le_one
      (show (1:ℝ) ≤ 2-L.δ by linarith [L.delta_lt])
    rwa [Real.rpow_one] at ht
  rw [c] at hh
  have h₁ := mul_le_mul_of_nonneg_right L.b_gamma (L.factor_bounds (L.order_closed j)).1
  linarith only [mul_le_mul_of_nonneg_right L.a_large hk,hg,h₁,hh,hv]

theorem step_ratio_cost (j : ℕ) : (93/100:ℝ)*L.stepAt j ≤ L.stepAt (j+1) := by
  unfold stepAt
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (L.step_ratio j) L.c_pos.le

theorem factor_step (j : ℕ) :
    (93/100:ℝ)*(L.orderAt j)^(1-L.δ) ≤ (L.orderAt (j+1))^(1-L.δ) := by
  have hh := Real.rpow_le_rpow (mul_nonneg (by norm_num : (0:ℝ) ≤ 93/100)
    (L.order_closed j).1) (L.step_ratio j) (sub_nonneg.mpr L.delta_lt.le)
  rw [Real.mul_rpow (by norm_num) (L.order_closed j).1] at hh
  have hl := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ)<93/100)
    (by norm_num) (sub_le_self 1 L.delta_pos.le)
  rw [Real.rpow_one] at hl
  exact le_trans (mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg
    (L.order_closed j).1 _)) hh

end BoundaryDomains.Clock.Curve
