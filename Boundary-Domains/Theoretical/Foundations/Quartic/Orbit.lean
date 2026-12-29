import Theoretical.Foundations.Quartic.RealRoots

/-! # The rational orbit of a real root contains all four roots -/

noncomputable section
namespace BoundaryDomains.RankCost

open Complex Polynomial
open scoped Classical ComplexConjugate

theorem carry_root (σ : ℂ →+* ℂ) {z : ℂ} {p : ℚ[X]} (h : aeval z p = 0) :
    aeval (σ z) p = 0 := by
  change aeval (rationalAction σ z) p = 0
  rw [aeval_algHom_apply,h,map_zero]

theorem orbit_roots {z y : ℂ} (σ : ℂ ≃+* ℂ) (he : σ z = y)
    (hi : conj z = z⁻¹) {p : ℚ[X]} (hp : p ≠ 0) (h : aeval y p = 0) :
    ({y,y⁻¹,z,conj z} : Finset ℂ) ⊆ (p.aroots ℂ).toFinset := by
  have hz : aeval z p = 0 := by
    simpa only [RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,← he,
      RingEquiv.symm_apply_apply] using carry_root σ.symm.toRingHom h
  have hc := carry_root (starRingEnd ℂ) hz
  have ha : aeval y⁻¹ p = 0 := by
    have hk : aeval (σ (conj z)) p = 0 := carry_root σ.toRingHom hc
    rwa [hi,map_inv₀,he] at hk
  intro x hx
  rw [Multiset.mem_toFinset,mem_aroots]
  refine ⟨hp,?_⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact h
  · exact ha
  · exact hz
  · exact hc

theorem orbit_card {z y : ℂ} (hy : 1 < ‖y‖) (hz : ‖z‖ = 1) (hc : conj z ≠ z) :
    ({y,y⁻¹,z,conj z} : Finset ℂ).card = 4 := by
  have hi : ‖y⁻¹‖ < 1 := by rw [norm_inv];exact inv_lt_one_of_one_lt₀ hy
  have he : ‖conj z‖ = 1 := (norm_conj z).trans hz
  have hn : y ∉ ({y⁻¹,z,conj z} : Finset ℂ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro (h|h|h) <;> have := congrArg norm h <;> linarith
  have hm : y⁻¹ ∉ ({z,conj z} : Finset ℂ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro (h|h) <;> have := congrArg norm h <;> linarith
  rw [Finset.card_insert_of_notMem hn,Finset.card_insert_of_notMem hm,
    Finset.card_pair hc.symm]

end BoundaryDomains.RankCost
