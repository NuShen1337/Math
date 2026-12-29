import Statement.Inverse.BinaryCost.SpellingLength

/-! # The clearing denominator uses at most the sum of the denominator lengths -/

noncomputable section
namespace BoundaryDomains.Short

open Finset
open scoped Classical

variable {I V : Type} [Fintype I] (S : I → Term V)

theorem denominator_bits (h : Nonempty I) :
    (denom S).size ≤ ∑ i, (S i).1.den.size := by
  classical
  have hi (s : Finset I) : ∏ i ∈ s, (S i).1.den ≤ 2^(∑ i ∈ s, (S i).1.den.size) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hs ih =>
      rw [prod_insert hs,sum_insert hs,pow_add]
      exact Nat.mul_le_mul (Nat.lt_size_self _).le ih
  obtain ⟨i⟩ := h
  apply Nat.size_le.mpr
  unfold denom
  rw [← insert_erase (mem_univ i),prod_insert (notMem_erase _ _),sum_insert (notMem_erase _ _),
    pow_add]
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (hi _))
  exact mul_lt_mul_of_pos_right (Nat.lt_size_self _) (by positivity)

theorem denominator_bound : denom S ≤ 2^(∑ i, (S i).1.den.size) := by
  cases isEmpty_or_nonempty I with
  | inl h => simp [denom]
  | inr h => exact (Nat.size_le.mp (denominator_bits S h)).le

theorem multiplicity_bound (i : I) :
    multiplicity S i ≤ 2^((∑ j, (S j).1.den.size) + ∑ j, (S j).1.num.natAbs.size) := by
  have hb := (Nat.div_le_self (denom S) (S i).1.den).trans (denominator_bound S)
  have hc : (S i).1.num.natAbs.size ≤ ∑ j, (S j).1.num.natAbs.size :=
    single_le_sum (f:=fun j => (S j).1.num.natAbs.size) (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [pow_add,multiplicity,integer,Int.natAbs_mul]
  exact Nat.mul_le_mul hb (Nat.size_le.mp hc).le

end BoundaryDomains.Short
