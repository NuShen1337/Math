import Theoretical.Hierarchy.Toda.TodaCountLiftModel
import Theoretical.Witness.WitnessProbability
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

namespace NPOracle.TodaCountLift

theorem lift_zero_divisible {d m : Nat} (h : d ∣ m) : d ^ 2 ∣ lift m := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨4 * d * a ^ 3 + 3 * d ^ 2 * a ^ 4, by unfold lift; ring⟩

private theorem lift_plus_one_factor (m : Nat) :
    ∃ cofactor : Nat, lift m + 1 = (m + 1) ^ 2 * cofactor := by
  cases m with
  | zero => exact ⟨1, rfl⟩
  | succ m =>
    refine ⟨3 * m ^ 2 + 4 * m + 2, ?_⟩
    unfold lift
    ring

theorem lift_minus_one_divisible {d m : Nat} (h : d ∣ m + 1) : d ^ 2 ∣ lift m + 1 := by
  obtain ⟨cofactor, hf⟩ := lift_plus_one_factor m
  obtain ⟨k, hk⟩ := h
  rw [hf, hk, mul_pow, Nat.mul_assoc]
  exact dvd_mul_right _ _

/-- Each application doubles the number of low-order bits forced to agree
with 0 or with −1. The count itself remains a natural number. -/
theorem lift_power_of_two (levels m : Nat) :
    (2 ^ (2 ^ levels)) ∣ iterateLift levels m + (m % 2) := by
  induction levels with
  | zero =>
    change 2 ∣ m + m % 2
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_mod]
    omega
  | succ levels ih =>
    have modulus : 2 ^ (2 ^ (levels + 1)) = (2 ^ (2 ^ levels)) ^ 2 := by
      rw [pow_succ 2 levels, pow_mul]
    rw [iterateLift, modulus]
    have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases hm with hz | ho
    · simp only [hz, Nat.add_zero] at ih ⊢
      exact lift_zero_divisible ih
    · rw [ho] at ih ⊢
      exact lift_minus_one_divisible ih

private theorem decode_add_multiple {d sum answer : Nat} (ha : answer < d)
    (hm : d ∣ sum + answer) : decode d sum = answer := by
  let r := sum % d
  have hr : r < d := Nat.mod_lt _ (by omega)
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_eq_of_lt ha] at hm
  change (r + answer) % d = 0 at hm
  change (d - r) % d = answer
  by_cases small : r + answer < d
  · rw [Nat.mod_eq_of_lt small] at hm
    have hz : r = 0 := by omega
    rw [hz, Nat.sub_zero, Nat.mod_self]
    omega
  · have hle : d ≤ r + answer := by omega
    rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega : r + answer - d < d)] at hm
    have hsub : d - r = answer := by omega
    rw [hsub, Nat.mod_eq_of_lt ha]

/-- One exact sum of nonnegative amplified witness counts determines the
number of outer assignments with odd inner counts. -/
theorem recover_odd_count {Outer : Type} [Fintype Outer] (levels : Nat) (innerCount : Outer → Nat)
    (hsize : Fintype.card Outer < 2 ^ (2 ^ levels)) :
    decode (2 ^ (2 ^ levels)) (∑ y, iterateLift levels (innerCount y)) =
      eventCount Outer (fun y => innerCount y % 2 = 1) := by
  let d := 2 ^ (2 ^ levels)
  have he : (∑ y, innerCount y % 2) = eventCount Outer (fun y => innerCount y % 2 = 1) := by
    classical
    unfold eventCount
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : innerCount y % 2 = 1
    · simp [h]
    · have z : innerCount y % 2 = 0 := by omega
      simp [z]
  have bounded : eventCount Outer (fun y => innerCount y % 2 = 1) ≤ Fintype.card Outer := by
    have hm := eventCount_mono (α := Outer) (P := fun y => innerCount y % 2 = 1) (Q := fun _ => True) (fun _ _ => trivial)
    simpa [eventCount] using hm
  apply decode_add_multiple (bounded.trans_lt hsize)
  rw [← he, ← Finset.sum_add_distrib]
  exact Finset.dvd_sum fun y _ => lift_power_of_two levels (innerCount y)

/-- Logarithmically many applications suffice for `b` outer fair bits.
The modulus itself has `2^levels + 1` binary digits. -/
theorem recover_odd_count_on_bits (b : Nat) (innerCount : (Fin b → Bool) → Nat) :
    let levels := Nat.log 2 b + 1
    decode (2 ^ (2 ^ levels)) (∑ y, iterateLift levels (innerCount y)) =
      eventCount (Fin b → Bool) (fun y => innerCount y % 2 = 1) := by
  refine recover_odd_count _ innerCount ?_
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_pow_succ_log_self (by decide) b)

end NPOracle.TodaCountLift
