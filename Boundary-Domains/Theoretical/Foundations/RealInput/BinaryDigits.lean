import Theoretical.Foundations.RealInput.WordLiterals

/-! # Computing binary lengths and individual numeral bits -/

noncomputable section
namespace BoundaryDomains.RealInput

open EtrInput Effective FiniteTest
open scoped Classical

variable {A : Type} [Primcodable A]

theorem powers_two : Primrec (fun i : ℕ => 2^i) := by
  have h := Primrec.nat_rec₁ (f := fun _ n => n*2) 1
    (Primrec.nat_mul.comp Primrec.snd (.const 2)).to₂
  refine h.of_eq ?_
  intro i
  induction i with
  | zero => rfl
  | succ i ih => exact (congrArg (fun n => n*2) ih).trans (pow_succ 2 i).symm

theorem binary_length : Primrec Nat.size := by
  have h : PrimrecRel (fun n i : ℕ => 2^(i-1) ≤ n) :=
    Primrec.nat_le.comp (powers_two.comp (Primrec.nat_sub.comp Primrec.snd (.const 1)))
      Primrec.fst
  refine (Primrec.nat_findGreatest .id h).of_eq ?_
  intro n
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨Nat.size_le.mpr Nat.lt_two_pow_self,fun hn => Nat.lt_size.mp (by omega),?_⟩
  intro j hj _ he
  exact (not_lt_of_ge (show n.size ≤ j-1 by omega)) (Nat.lt_size.mpr he)

theorem single_bit : Primrec₂ Nat.testBit := by
  have h : PrimrecRel (fun n j : ℕ => n / 2^j % 2 = 1) :=
    Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.nat_div.comp Primrec.fst
      (powers_two.comp Primrec.snd)) (.const 2)) (.const 1)
  exact h.decide.of_eq (fun _ _ => Nat.testBit_eq_decide_div_mod_eq.symm)

theorem binary_number : Primrec binary := by
  refine bit_field.comp ?_
  refine (Primrec.list_map (Primrec.list_range.comp binary_length) single_bit).of_eq ?_
  intro n
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp

end BoundaryDomains.RealInput
