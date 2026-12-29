import Theoretical.Bounds.LocalIndex.ProductResidues
import Theoretical.Bounds.LocalIndex.PadicTest

/-! # Computing the actual additive index by the residue homomorphism -/

noncomputable section
namespace BoundaryDomains.Bounds.LocalIndex

open Finset Matrix Module
open scoped Classical

variable {d r p n : ℕ} {R S : Type} [CommRing R] [CommRing S]
variable {A : Block ℤ d d} {T : Block ℚ d d}

theorem inputs_kernel (D : Factors T.num r) (p : ℕ) [Fact p.Prime] :
    inputs T p = (residues p D).ker := by
  ext x
  exact (input_iff T p x).trans (residues_test D p x).symm

theorem input_index (D : Factors T.num r) (p : ℕ) [Fact p.Prime] :
    (inputs T p).index = p ^ poleSum D p := by
  rw [inputs_kernel D,AddSubgroup.index_ker,
    AddMonoidHom.range_eq_top_of_surjective _ (residues_onto D p)]
  have he : Nat.card (↥(⊤ : AddSubgroup (Digits p (pole D p)))) =
      Nat.card (Digits p (pole D p)) := by
    exact Nat.card_congr (Equiv.Set.univ _)
  exact he.trans (digits_size _ _)

theorem index_log (D : Factors T.num r) (p : ℕ) [hp : Fact p.Prime] :
    length T p = poleSum D p := by
  rw [length,input_index D,Nat.log_pow hp.out.one_lt]

theorem cost_log (D : Factors T.num r) (hp : p.Prime) :
    costAt T p = poleSum D p := by
  let : Fact p.Prime := ⟨hp⟩
  rw [costAt,dite_eq_left hp,index_log D]

end BoundaryDomains.Bounds.LocalIndex
