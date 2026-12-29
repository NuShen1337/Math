import Theoretical.Inverse.Advance.PriceShape
import Theoretical.Inverse.Profiles.CostGrowth

/-! # Comparing two positive readings by a tangent instead of an exponential bound -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem cap_between (hy : y ∈ Set.Icc (0:ℝ) 1) :
    L.site y ≤ L.cap y ∧ L.a*(L.cap y)^L.δ ≤ y := by
  refine ⟨le_min (L.site_spec hy).1.2 (L.site_bounds hy).2,?_⟩
  rcases le_total y L.a with h|h
  · exact (L.cap_read hy.1 h).le
  rw [L.cap_eq h,Real.one_rpow,mul_one]
  exact h

theorem tangent_increment (hs : 0 < s) (hx : s ≤ x)
    (he : L.a*x^L.δ ≤ L.arc s) :
    L.a*(x-s) ≤ L.b*L.γ*L.gapFactor s*x := by
  have hn := hs.trans_le hx
  have hu := Real.rpow_le_rpow hs.le hx L.delta_pos.le
  have hv : x^(1-L.δ)*s^2 ≤ L.gapFactor s*x := by
    rw [← L.factor_cancel hs,mul_comm _ (L.gapFactor s),← mul_assoc]
    have hh := mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg hn.le (1-L.δ))
    rw [← Real.rpow_add hn,sub_add_cancel,Real.rpow_one] at hh
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ L.gapFactor s from
      Real.rpow_nonneg hs.le _)]
  have h : L.a*(x^L.δ-s^L.δ) ≤ L.b*s^2 := by rw [arc] at he; linarith
  have hk := mul_le_mul_of_nonneg_left h (mul_nonneg L.gamma_pos.le
    (Real.rpow_nonneg hn.le (1-L.δ)))
  linarith only [hk,mul_le_mul_of_nonneg_left (L.power_step_tangent hn hs.le) L.a_pos.le,
    mul_le_mul_of_nonneg_left hv (mul_nonneg L.b_pos.le L.gamma_pos.le)]

theorem small_gain (hs : s ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ L.b*L.γ*L.gapFactor s ∧ L.b*L.γ*L.gapFactor s ≤ 1/32 := by
  have hn := mul_nonneg L.b_pos.le L.gamma_pos.le
  exact ⟨mul_nonneg hn (L.factor_bounds hs).1,
    (mul_le_of_le_one_right hn (L.factor_bounds hs).2).trans L.b_gamma⟩

end BoundaryDomains.Clock.Curve
