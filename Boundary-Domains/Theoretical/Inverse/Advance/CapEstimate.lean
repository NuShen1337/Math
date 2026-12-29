import Theoretical.Inverse.Advance.PowerIncrements
import Theoretical.Inverse.Profiles.GainSlope

/-! # The two inferred spectral positions differ by at most four percent -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem cap_estimate (hy : y ∈ Set.Ioc (0:ℝ) 1) :
    L.cap y ≤ (26/25:ℝ)*L.site y ∧ L.cap y-L.site y ≤
      (11/10:ℝ)*L.b*L.γ*L.gapFactor (L.site y)*L.site y := by
  obtain ⟨hs,he⟩ := L.site_spec (Set.Ioc_subset_Icc_self hy)
  obtain ⟨hh,hk⟩ := L.cap_between (Set.Ioc_subset_Icc_self hy)
  have hn := L.tangent_increment (L.site_positive hy) hh (hk.trans_eq he.symm)
  obtain ⟨hl,hu⟩ := L.small_gain hs
  have ht := mul_le_mul_of_nonneg_right L.a_large (sub_nonneg.mpr hh)
  have hv := mul_le_mul_of_nonneg_right hu (L.cap_spec hy.1.le).1
  have hx : L.cap y ≤ (26/25:ℝ)*L.site y := by linarith [hs.1]
  refine ⟨hx,?_⟩
  linarith only [ht,hn,mul_le_mul_of_nonneg_left hx hl,mul_nonneg hl hs.1]

theorem excess_upper (hy : y ∈ Set.Ioc (0:ℝ) 1) :
    L.excess (L.cap y) ≤ (17/10:ℝ)*L.b^2*(L.site y)^2*(L.ratio (L.site y))^2 := by
  have hk := Set.Ioc_subset_Icc_self hy
  have hs := (L.site_spec hk).1
  have ht := L.cap_spec hy.1.le
  have hw : L.ratio (L.cap y) ≤ (26/25:ℝ)*L.ratio (L.site y) := by
    apply le_of_mul_le_mul_left _ (L.site_positive hy)
    linarith only [L.ratio_weighted hs ht (L.cap_between hk).1,
      mul_le_mul_of_nonneg_right (L.cap_estimate hy).1 (L.ratio_pos hs).le]
  have hu := mul_le_mul (L.cap_estimate hy).1 hw (L.ratio_pos ht).le
    (mul_nonneg (by norm_num) hs.1)
  have he := pow_le_pow_left₀ (mul_nonneg ht.1 (L.ratio_pos ht).le) hu 2
  unfold excess
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg L.b),
    sq_nonneg (L.b*L.site y*L.ratio (L.site y))]

end BoundaryDomains.Clock.Curve
