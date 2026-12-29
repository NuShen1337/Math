import Theoretical.Inverse.MovingForms.MovingCompression

/-! # The explicit bound on a compressed positive power -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem compression_bound (hR : 0 ≤ R) (hR' : R ≤ 1)
    (hH : 0 ≤ H) (hH' : H ≤ 1) (ht : t ≤ 1)
    (hr : r ∈ Set.Ioc (0:ℝ) 1) (hp : IsProjection P) (h₁ : ‖P‖ = 1)
    (he : L.pencil R H t * P = L.gap t r • P) :
    ‖P * R^L.p * P‖ ≤ r + L.excess r := by
  let S := R^L.p
  let T := L.a • R^L.q - (t*L.c) • S - L.gap t r • (1 : Square d)
  let k := L.a/(L.a-L.c*L.γ)*(L.steep r)^2
  have hs : star S = S := (hR.posSemidef.isHermitian.pow _).eq
  have hT : star T = T := by
    have hq : star (R^L.q) = R^L.q := (hR.posSemidef.isHermitian.pow _).eq
    simp only [T,star_sub,star_smul,star_trivial,hs,hq,star_one]
  have hk : 0 ≤ k := mul_nonneg (div_nonneg L.a_pos.le
    (sub_nonneg.mpr L.c_gamma.le)) (sq_nonneg _)
  have hv : T*P = -(L.b • (S*H*(S*P))) := L.residual_projection he
  have hi := Set.Ioc_subset_Icc_self hr
  obtain ⟨E,W,hE,hD,hB,hW⟩ := L.moving_factors hR hR' ht hr
  obtain ⟨hl,hu⟩ := L.spin_bound hR hR'
  have hn := matrix_bound hH hH'
  have hz := L.spin_from_error h₁ hn hi hv hD hE (matrix_bound hl hu)
  have hx := L.absorb_error hi (norm_nonneg _) hz
  have ha := L.residual_sign hp hH hs hv
  have hb := drop_linear (inv_nonneg.mpr (L.drift_positive ht hr).le) hp ha hB
  have hc := L.remainder_bound hk hp hn hs hT hv hW
  exact compression_norm hp hl hr.1.le (L.excess_nonneg r)
    (hb.trans (hc.trans (smul_le_smul_of_nonneg_right hx zero_le_one)))

end BoundaryDomains.Clock.Curve
