import Theoretical.Bounds.LocalIndex.LocalQuotient
import Theoretical.Bounds.Smith.MaxPole

/-! # The exponent and size of a diagonal residue quotient -/

noncomputable section
namespace BoundaryDomains.Bounds.LocalIndex

open scoped Classical

open Finset Matrix

variable {d r p n : ℕ} [hp : Fact p.Prime] {T : Block ℚ d d} {f : Fin r → ℕ}

theorem digit_annihilator :
    (∀ y : Digits p f, p^n • y = 0) ↔ univ.sup f ≤ n := by
  rw [Finset.sup_le_iff]
  constructor
  · intro h i _
    have hi := congrFun (h (fun _ => 1)) i
    change p^n • (1 : ZMod (p^(f i))) = 0 at hi
    rw [nsmul_eq_mul,mul_one,ZMod.natCast_eq_zero_iff] at hi
    exact (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp hi
  · intro h y
    funext i
    have hi : (↑(p^n : ℕ) : ZMod (p^(f i))) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr
        ((Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mpr (h i (mem_univ _)))
    change p^n • y i = 0
    rw [nsmul_eq_mul,hi,zero_mul]

theorem input_annihilator {A : (Fin d → ℤ_[p]) →+ Digits p f}
    (h : inputs T p = A.ker) (ha : Function.Surjective A) :
    (∀ x, p^n • x ∈ inputs T p) ↔ univ.sup f ≤ n := by
  rw [← digit_annihilator (p := p),h]
  constructor
  · intro hx y
    obtain ⟨x,rfl⟩ := ha y
    rw [← map_nsmul]
    exact hx x
  · intro hy x
    change A (p^n • x) = 0
    rw [map_nsmul]
    exact hy _

theorem local_quotient {A : (Fin d → ℤ_[p]) →+ Digits p f}
    (h : inputs T p = A.ker) (ha : Function.Surjective A) :
    T.den.factorization p = univ.sup f ∧
      (inputs T p).index = p^(∑ i, f i) ∧ length T p = ∑ i, f i := by
  have hi : (inputs T p).index = p^(∑ i, f i) := by
    rw [h,AddSubgroup.index_ker,AddMonoidHom.range_eq_top_of_surjective _ ha]
    have he : Nat.card (↥(⊤ : AddSubgroup (Digits p f))) = Nat.card (Digits p f) :=
      Nat.card_congr (Equiv.Set.univ _)
    exact he.trans (digits_size _ _)
  refine ⟨?_,hi,by rw [length,hi,Nat.log_pow hp.out.one_lt]⟩
  obtain ⟨r,⟨D⟩⟩ := integral_factors T.num
  have he (n : ℕ) : T.den.factorization p ≤ n ↔ univ.sup f ≤ n := by
    rw [← max_pole D hp.out,← input_annihilator h ha,
      input_annihilator (inputs_kernel D p) (residues_onto D p)]
  exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)

end BoundaryDomains.Bounds.LocalIndex
