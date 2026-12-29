import Statement.Foundations.LoopMachine.StackCost
import Mathlib.Data.Nat.Size
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Counting successful tests for natural-number instructions -/

namespace BoundaryDomains.Bounded.Stack

open Finset

theorem initial_tally (x k : ℕ) (h : k ≤ x) :
    (∑ i ∈ range x, if i < k then 1 else 0) = k := by
  have hi : (range x).filter (fun i => i < k) = range k := by
    ext i
    rw [mem_filter,mem_range,mem_range]
    exact and_iff_right_of_imp fun hi => hi.trans_le h
  rw [← sum_filter,hi]
  simp

theorem division_tally (x y : ℕ) :
    (∑ i ∈ range x, if y ≠ 0 ∧ (i+1)*y ≤ x then 1 else 0) = x/y := by
  by_cases h : y = 0
  · simp [h]
  refine Eq.trans ?_ (initial_tally x (x/y) (Nat.div_le_self _ _))
  apply sum_congr rfl
  intro i _
  have hi : y ≠ 0 ∧ (i+1)*y ≤ x ↔ i < x/y := by
    rw [and_iff_right h,← Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero h),Nat.succ_le_iff]
  simp only [hi]

theorem width_tally (x : ℕ) :
    (∑ i ∈ range x, if x >>> i = 0 then 0 else 1) = x.size := by
  refine Eq.trans ?_ (initial_tally x x.size (Nat.size_le.mpr Nat.lt_two_pow_self))
  apply sum_congr rfl
  intro i _
  simp only [Nat.shiftRight_eq_div_pow,Nat.lt_size]
  by_cases hi : 2^i ≤ x
  · have hp : 0 < x / 2^i := Nat.div_pos hi (Nat.pow_pos (by decide))
    rw [ite_eq_right hp.ne',ite_eq_left hi]
  · rw [Nat.div_eq_of_lt (lt_of_not_ge hi),ite_eq_left rfl,ite_eq_right hi]

theorem shift_tally (x i : ℕ) : x >>> (i+1) = (x >>> i) / 2 := by
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,pow_succ,Nat.div_div_eq_div_mul]

theorem bit_tally (x i : ℕ) : (x.testBit i).toNat = (x >>> i) % 2 := by
  rw [Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (x/2^i) with h|h <;> simp [h]

end BoundaryDomains.Bounded.Stack
