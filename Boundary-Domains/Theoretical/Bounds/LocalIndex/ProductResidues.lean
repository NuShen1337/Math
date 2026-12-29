import Theoretical.Bounds.LocalIndex.CommonValue
import Theoretical.Bounds.LocalIndex.CoordinatesDvd

/-! # Independent residue coordinates and a surjection onto their product -/

noncomputable section
namespace BoundaryDomains.Bounds.LocalIndex

open Finset Matrix Module
open scoped Classical

variable {d r p n : ℕ} {R S : Type} [CommRing R] [CommRing S]
variable {A : Block ℤ d d} {T : Block ℚ d d}

variable [Fact p.Prime]

theorem padic_factors (D : Factors T.num r) (p : ℕ) [Fact p.Prime] :
    ∃ E : Factors (applyZ p T.num) r, E.pivot = (fun i => (D.pivot i:ℤ_[p])) ∧
      E.right = applyZ p D.right :=
  transfer D (Int.castRingHom ℤ_[p]) (Int.cast_injective (α := ℤ_[p]))

theorem residues_onto (D : Factors T.num r) (p : ℕ) [Fact p.Prime] :
    Function.Surjective (residues p D) := by
  obtain ⟨E,_,he⟩ := padic_factors D p
  intro y
  obtain ⟨x,hx⟩ := right_onto E (fun i => ((y i).val:ℤ_[p]))
  change E.right *ᵥ x = _ at hx
  rw [he] at hx
  refine ⟨x,?_⟩
  funext i
  change PadicInt.toZModPow (pole D p i) ((applyZ p D.right *ᵥ x) i) = y i
  rw [hx,map_natCast,ZMod.natCast_zmod_val]

theorem residues_test (D : Factors T.num r) (p : ℕ) [Fact p.Prime] (x : Fin d → ℤ_[p]) :
    residues p D x = 0 ↔ ∀ i, (T.den:ℤ_[p]) ∣ (applyZ p T.num *ᵥ x) i := by
  obtain ⟨E,ha,he⟩ := padic_factors D p
  rw [coordinate_dvd E,ha,he,funext_iff]
  exact forall_congr' fun i => one_congruence (D.nonzero i) T.den_ne_zero _

theorem digits_size (p : ℕ) [Fact p.Prime] (f : Fin r → ℕ) :
    Nat.card (Digits p f) = p^(∑ i, f i) := by
  rw [Nat.card_pi,← Finset.prod_pow_eq_pow_sum]
  exact prod_congr rfl fun i _ => by rw [Nat.card_eq_fintype_card,ZMod.card]

end BoundaryDomains.Bounds.LocalIndex
