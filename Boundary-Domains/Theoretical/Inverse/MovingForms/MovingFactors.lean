import Theoretical.Inverse.Moving.WeightedSecant
import Theoretical.Inverse.Spectra.SpectralOrder

/-! # Spectral coordinates for the two different powers of the same contraction -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem fractional_power (hs : 0 ≤ s) :
    (s^L.p)^L.δ = s^L.q := by
  have hp : (L.p:ℝ) ≠ 0 := by exact_mod_cast (L.hq.trans L.hp).ne'
  rw [← Real.rpow_natCast_mul hs,δ,γ,inv_div,mul_div_cancel₀ _ hp,Real.rpow_natCast]

theorem power_frame (hR : 0 ≤ R) (hR' : R ≤ 1) :
    ∃ (U : unitary (Square d)) (w : Fin d → ℝ),
      (∀ i, w i ∈ Set.Icc (0:ℝ) 1) ∧ R^L.p = form U w ∧
      R^L.q = form U (fun i => (w i)^L.δ) := by
  let h := hR.posSemidef.isHermitian
  refine ⟨h.eigenvectorUnitary,fun i => (values h i)^L.p,fun i => ?_,?_,?_⟩
  · obtain ⟨hl,hu⟩ := value_window hR hR' i
    exact ⟨pow_nonneg hl _,pow_le_one₀ hl hu⟩
  · rw [form_pow,← represent h]
  · have hh (i : Fin d) : ((values h i)^L.p)^L.δ = (values h i)^L.q :=
      L.fractional_power (value_window hR hR' i).1
    simp only [hh,form_pow,← represent h]

theorem form_le_const (U : unitary (Square d)) {f : Fin d → ℝ} (h : ∀ i, f i ≤ x) :
    form U f ≤ x • (1 : Square d) := by
  rw [← form_const U]
  exact form_mono U h

theorem form_positive (U : unitary (Square d)) {f : Fin d → ℝ} (h : ∀ i, 0 ≤ f i) :
    0 ≤ form U f := by
  rw [← form_zero U]
  exact form_mono U h

theorem form_norm (U : unitary (Square d)) {f : Fin d → ℝ} (hx : 0 ≤ x)
    (h : ∀ i, 0 ≤ f i ∧ f i ≤ x) : ‖form U f‖ ≤ x := by
  rw [form,StarAlgEquiv.norm_map,l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg hx]
  intro i
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h _).1]
  exact (h _).2

end BoundaryDomains.Clock.Curve
