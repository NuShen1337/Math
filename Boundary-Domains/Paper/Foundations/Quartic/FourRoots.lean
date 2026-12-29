import Theoretical.Foundations.Quartic.DegreeFix

/-! # Lemma 16.1, the four roots and irreducibility over the rationals -/

noncomputable section
namespace BoundaryDomains.RankCost

open Complex Polynomial
open scoped Classical ComplexConjugate

theorem four_roots :
    Irreducible testPolynomial ∧
    ∃ (r : ℝ) (z : ℂ), 3/2 < r ∧ 0 < r⁻¹ ∧ ‖z‖ = 1 ∧ conj z ≠ z ∧
      (testPolynomial.aroots ℂ).toFinset = {(r:ℂ),(r:ℂ)⁻¹,z,conj z} ∧
      (testPolynomial.aroots ℂ).toFinset.card = 4 := by
  obtain ⟨r,z,σ,hr,ht,_,hc,hi,hz,he⟩ := four_points
  have hr' : 0 < r := by linarith
  have hl : 1 < ‖(r:ℂ)‖ := by
    rw [norm_real,Real.norm_of_nonneg hr'.le]
    linarith
  have hp := test_root (show (r:ℂ) ≠ 0 by exact_mod_cast hr'.ne') ht
  have hb := orbit_roots σ he hi test_monic.ne_zero hp
  have hv := orbit_card hl hz hc
  have hle : (testPolynomial.aroots ℂ).toFinset.card ≤ 4 := by
    rw [← test_degree]
    exact (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)
  have hq := Finset.eq_of_subset_of_card_le hb (hle.trans_eq hv.symm)
  exact ⟨test_irreducible,r,z,hr,inv_pos.mpr hr',hz,hc,hq.symm,hq.symm ▸ hv⟩

end BoundaryDomains.RankCost
