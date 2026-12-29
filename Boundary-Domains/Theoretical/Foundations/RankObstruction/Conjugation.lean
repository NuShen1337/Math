import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.NumberTheory.Zsqrtd.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Extending the quadratic conjugation to arbitrary complex coefficients -/

noncomputable section
namespace BoundaryDomains.Conjugates

theorem extend_coefficients (R : Type) [CommRing R] [Algebra R ℂ] [FaithfulSMul R ℂ]
    (e : R ≃+* R) : ∃ σ : ℂ ≃+* ℂ, ∀ r : R, σ (algebraMap R ℂ r) = algebraMap R ℂ (e r) := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis R ℂ
  let v := (fun a : s => (a:ℂ))
  let S := Algebra.adjoin R (Set.range v)
  let : IsAlgClosure S ℂ := IsAlgClosed.isAlgClosure_of_transcendence_basis v hs
  let f : MvPolynomial s R ≃ₐ[R] S := hs.1.aevalEquiv
  let g : S ≃+* S := f.symm.toRingEquiv.trans
    ((MvPolynomial.mapEquiv s e).trans f.toRingEquiv)
  have hg (r : R) : g (algebraMap R S r) = algebraMap R S (e r) := by
    change f (MvPolynomial.mapEquiv s e (f.symm (algebraMap R S r))) = _
    rw [f.symm.commutes]
    change f (MvPolynomial.mapEquiv s e (MvPolynomial.C r)) = _
    rw [MvPolynomial.mapEquiv_apply,MvPolynomial.map_C]
    exact f.commutes (e r)
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ g,fun r => ?_⟩
  change IsAlgClosure.equivOfEquiv ℂ ℂ g (algebraMap S ℂ (algebraMap R S r)) =
    algebraMap S ℂ (algebraMap R S (e r))
  rw [IsAlgClosure.equivOfEquiv_algebraMap,hg]

theorem conjugate_sqrt13 :
    ∃ σ : ℂ ≃+* ℂ, σ (Real.sqrt 13 : ℂ) = -(Real.sqrt 13 : ℂ) := by
  have hd : (0:ℤ) ≤ 13 := by decide
  have hsq : ∀ n : ℤ, 13 ≠ n*n := by
    intro n
    by_cases h : n ≤ -4
    · nlinarith
    by_cases h' : n ≤ 3
    · nlinarith
    nlinarith
  let R := Zsqrtd 13
  let f : R →+* ℂ := Complex.ofRealHom.comp (Zsqrtd.toReal hd)
  let : Algebra R ℂ := f.toAlgebra
  have hf : Function.Injective f := Complex.ofReal_injective.comp (Zsqrtd.toReal_injective hd hsq)
  let : FaithfulSMul R ℂ := (faithfulSMul_iff_algebraMap_injective R ℂ).mpr hf
  obtain ⟨σ,hσ⟩ := extend_coefficients R ((starRingAut : R ≃+* R))
  have he : algebraMap R ℂ (Zsqrtd.sqrtd (d := 13)) = (Real.sqrt 13 : ℂ) := by
    change (↑(Zsqrtd.toReal hd Zsqrtd.sqrtd) : ℂ) = _
    simp [Zsqrtd.toReal_apply]
  have hs : (starRingAut : R ≃+* R) Zsqrtd.sqrtd = -(Zsqrtd.sqrtd (d := 13)) := by
    change star (Zsqrtd.sqrtd (d := 13)) = _
    ext <;> simp
  refine ⟨σ,?_⟩
  rw [← he,hσ,hs,map_neg]

end BoundaryDomains.Conjugates
