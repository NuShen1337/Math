import Theoretical.Foundations.Quartic.CirclePair
import Theoretical.Foundations.Quartic.Orbit

/-! # Degree four forced by the four distinct conjugates -/

noncomputable section
namespace BoundaryDomains.RankCost

open Complex Polynomial
open scoped Classical ComplexConjugate

theorem orbit_degree {z y : ℂ} (σ : ℂ ≃+* ℂ) (he : σ z = y)
    (hy : 1 < ‖y‖) (hz : ‖z‖ = 1) (hc : conj z ≠ z) (hi : conj z = z⁻¹)
    {p : ℚ[X]} (hp : p ≠ 0) (h : aeval y p = 0) :
    4 ≤ p.natDegree := by
  calc
    4 = ({y,y⁻¹,z,conj z} : Finset ℂ).card := (orbit_card hy hz hc).symm
    _ ≤ (p.aroots ℂ).toFinset.card :=
      Finset.card_le_card (orbit_roots σ he hi hp h)
    _ ≤ (p.aroots ℂ).card := Multiset.toFinset_card_le _
    _ ≤ _ := (Polynomial.card_roots' _).trans Polynomial.natDegree_map_le

theorem test_irreducible : Irreducible testPolynomial := by
  obtain ⟨r,z,σ,hr,ht,_,hc,hi,hz,he⟩ := four_points
  have hr' : 1 < ‖(r:ℂ)‖ := by
    rw [norm_real,Real.norm_of_nonneg (by linarith : 0 ≤ r)]
    linarith
  have hn : (r:ℂ) ≠ 0 := fun he => by rw [he,norm_zero] at hr';linarith
  have hp := test_root hn ht
  have hm : IsIntegral ℚ (r:ℂ) := ⟨_,test_monic,hp⟩
  have hdeg := orbit_degree σ he hr' hz hc hi (minpoly.ne_zero hm) (minpoly.aeval ℚ (r:ℂ))
  have heq : testPolynomial = minpoly ℚ (r:ℂ) :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hm) test_monic
      (minpoly.dvd _ _ hp) (test_degree.le.trans hdeg)
  rw [heq]
  exact minpoly.irreducible hm

end BoundaryDomains.RankCost
