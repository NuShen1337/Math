import Theoretical.Inverse.Moving.SecantBound
import Theoretical.Inverse.Profiles.GainSlope

/-! # The quadratic remainder fits the explicit correction -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem excess_nonneg (x : ℝ) : 0 ≤ L.excess x := by unfold excess; positivity

theorem absorb_error (hr : r ∈ Set.Icc (0:ℝ) 1) {z : ℝ} (hz : 0 ≤ z)
    (h : z ≤ r + L.b * L.steep r * z) :
    L.b^2 * (L.a/(L.a-L.c*L.γ)*(L.steep r)^2) * z^2 ≤ L.excess r := by
  have hb := (L.steep_room hr).1
  have hu := L.steep_base hr
  have hv := L.ratio_pos hr
  have hw : (L.a-3*L.b*L.ratio r)*z ≤ r*(L.a-L.c*L.ratio r) := by
    rw [steep,← mul_div_assoc,div_mul_eq_mul_div,← sub_le_iff_le_add',
      le_div_iff₀ hu] at h
    rw [c] at h ⊢
    linarith
  have ht : L.steep r*z ≤ (1/(L.a-3*L.b*L.ratio r))*(r*L.ratio r) := by
    rw [steep,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff₀ hu hb]
    linarith only [mul_le_mul_of_nonneg_left hw hv.le]
  have hk := pow_le_pow_left₀ (mul_nonneg (L.steep_pos hr).le hz) ht 2
  have ha := div_nonneg L.a_pos.le (sub_nonneg.mpr L.c_gamma.le)
  have h₁ := mul_le_mul_of_nonneg_left hk (mul_nonneg (sq_nonneg L.b) ha)
  have h₂ := mul_le_mul_of_nonneg_left (L.steep_comparison hr)
    (mul_nonneg (sq_nonneg L.b) (sq_nonneg (r*L.ratio r)))
  rw [excess]
  linarith only [h₁,h₂]

end BoundaryDomains.Clock.Curve
