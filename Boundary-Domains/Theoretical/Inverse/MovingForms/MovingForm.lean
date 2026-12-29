import Theoretical.Inverse.MovingForms.MovingFactors

/-! # Two spectral multipliers reconstructed on the original space -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem gap_form (U : unitary (Square d)) (f : Fin d → ℝ) (r t : ℝ) :
    form U (fun i => L.gap t (f i) - L.gap t r) =
      L.a • form U (fun i => (f i)^L.δ) - (t*L.c) • form U f -
        L.gap t r • (1 : Square d) := by
  rw [form_sub,form_const]
  unfold gap
  rw [form_sub,form_real,form_real]

theorem spectral_factors {S T : Square d} (U : unitary (Square d))
    (f : Fin d → ℝ) (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1)
    (hs : S = form U f)
    (hh : T = form U (fun i => L.gap t (f i) - L.gap t r))
    (hr : r ∈ Set.Ioc (0:ℝ) 1) (ht : t ≤ 1) :
    ∃ E W : Square d, ‖E‖ ≤ L.steep r ∧ E*T = S-r • (1 : Square d) ∧
      S-r • (1 : Square d) = (L.drift t r)⁻¹ • T + T*W*T ∧
      S*W*S ≤ (L.a/(L.a-L.c*L.γ)*(L.steep r)^2) • (1 : Square d) := by
  let h := Set.Ioc_subset_Icc_self hr
  refine ⟨form U (fun i => L.quotient t r (f i)),form U (fun i => L.bend t r (f i)),
    form_norm U (L.steep_pos h).le (fun i => L.quotient_bounds ht h (hf i)),?_,?_,?_⟩
  · rw [hs,hh,← form_mul,← form_const U,← form_sub]
    exact congrArg (form U) (funext fun i => L.quotient_eq ht h (hf i))
  · rw [hs,hh,← form_const U r,← form_sub,← form_mul,← form_mul,← form_real,← form_add]
    exact congrArg (form U) (funext fun i => L.bend_eq ht h (hf i))
  · rw [hs,← form_mul,← form_mul]
    exact form_le_const U fun i => L.weighted_bend ht hr (hf i)

theorem moving_factors (hR : 0 ≤ R) (hR' : R ≤ 1) (ht : t ≤ 1)
    (hr : r ∈ Set.Ioc (0:ℝ) 1) :
    let S := R^L.p
    let T := L.a • R^L.q - (t*L.c) • S - L.gap t r • (1 : Square d)
    ∃ E W : Square d, ‖E‖ ≤ L.steep r ∧ E*T = S-r • (1 : Square d) ∧
      S-r • (1 : Square d) = (L.drift t r)⁻¹ • T + T*W*T ∧
      S*W*S ≤ (L.a/(L.a-L.c*L.γ)*(L.steep r)^2) • (1 : Square d) := by
  obtain ⟨U,f,hf,hs,hq⟩ := L.power_frame hR hR'
  exact L.spectral_factors U f hf hs (by rw [L.gap_form,hq,hs]) hr ht

end BoundaryDomains.Clock.Curve
