import Theoretical.Bounds.Smith.ClearedFactors

/-! # The split left factor neither introduces nor removes a divisibility condition -/

noncomputable section
namespace BoundaryDomains.Bounds.LocalIndex

open Finset Matrix Module
open scoped Classical

variable {d r p n : ℕ} {R S : Type} [CommRing R] [CommRing S]
variable {A : Block ℤ d d} {T : Block ℚ d d}

theorem image_dvd (b : R) (X : Block R d r) {x : Fin r → R} (hx : ∀ i, b ∣ x i)
    (j : Fin d) : b ∣ (X *ᵥ x) j := by
  change b ∣ ∑ i, X j i * x i
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (hx i) (X j i)

theorem left_dvd {L : Block R d r} {U : Block R r d} (h : U * L = 1) (b : R)
    (x : Fin r → R) : (∀ i, b ∣ (L *ᵥ x) i) ↔ ∀ j, b ∣ x j := by
  refine ⟨fun hh j => ?_,image_dvd b L⟩
  have ht := image_dvd b U hh j
  rwa [mulVec_mulVec,h,one_mulVec] at ht

theorem coordinate_dvd {M : Block R d d} (D : Factors M r) (b : R) (x : Fin d → R) :
    (∀ i, b ∣ (M *ᵥ x) i) ↔ ∀ j, b ∣ D.pivot j * (D.right *ᵥ x) j := by
  conv_lhs => rw [← D.recover]
  simp only [← mulVec_mulVec,left_dvd D.left_inv,mulVec_diagonal]

theorem right_onto {M : Block R d d} (D : Factors M r) :
    Function.Surjective (fun x => D.right *ᵥ x) := by
  intro y
  exact ⟨D.put *ᵥ y, by simp only [mulVec_mulVec,D.right_inv,one_mulVec]⟩

end BoundaryDomains.Bounds.LocalIndex
