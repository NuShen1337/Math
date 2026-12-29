import Theoretical.Inverse.Advance.OrbitBasics
import Theoretical.Inverse.Advance.PriceShape

/-! # The fractional coordinate decreases by a controlled amount -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem fractional_drop (hr : 0 ≤ r) (h : r ≤ s) (hs : s ≤ 1)
    (he : L.arc s - L.arc r = L.c*s) :
    (16/17:ℝ)*L.c*s ≤ s^L.δ-r^L.δ ∧
    L.a*(s^L.δ-r^L.δ) ≤ L.c*s := by
  have hu := mul_le_mul_of_nonneg_left (L.power_grow hr h hs) L.gamma_pos.le
  rw [← mul_assoc,L.gamma_delta,one_mul] at hu
  have ht : 0 ≤ s^L.δ-r^L.δ := sub_nonneg.mpr (Real.rpow_le_rpow hr h L.delta_pos.le)
  have hw : s^2-r^2 ≤ 2*(s-r) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2-s-r by linarith)]
  have hh : L.a+2*L.b*L.γ ≤ 17/16 := by
    rw [a]; linarith [L.b_gamma,L.b_pos]
  have hv := mul_le_mul_of_nonneg_right hh ht
  unfold arc at he
  constructor
  · linarith only [he,hv,mul_le_mul_of_nonneg_left hw L.b_pos.le,
      mul_le_mul_of_nonneg_left hu L.b_pos.le]
  · linarith only [he,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr h 2) L.b_pos.le]

theorem arc_drop (j : ℕ) :
    L.arc (L.orderAt j) - L.arc (L.orderAt (j+1)) = L.c*L.orderAt j := by
  rw [L.order_read,L.order_read,L.level_step,stepAt,sub_sub_cancel]

theorem drop_bounds (j : ℕ) :
    (16/17:ℝ)*L.c*L.orderAt j ≤ (L.orderAt j)^L.δ-(L.orderAt (j+1))^L.δ ∧
    L.a*((L.orderAt j)^L.δ-(L.orderAt (j+1))^L.δ) ≤ L.c*L.orderAt j :=
  L.fractional_drop (L.order_closed _).1 (L.order_decreasing (Nat.le_succ _))
    (L.order_mem j).2 (L.arc_drop j)

end BoundaryDomains.Clock.Curve
