import Theoretical.Witness.HiddenExactOneBatch
import Theoretical.Quantum.OrderedDeutschUpper

open Filter

namespace NPOracle.OrderedWitness

open QuantumQuery

/-- Deutsch's exact algorithm uses only genuine one-test NP queries in the
hidden-witness model, with arbitrary zero-width slots allowed around the batch. -/
theorem hidden_exact_single_batch_upper {a marks r m tests directBudget : Nat}
    {width : Nat → Nat} (htests : 1 ≤ tests)
    (hwidth : positiveWidths width r = if m = 0 then [] else [m])
    (hm : (a + 1) / 2 ≤ m) : HiddenAchieves a marks width r tests directBudget 1 := by
  apply hidden_achieves_of_linear_bit htests
  apply linear_bit_achieves_compress_empty.mpr
  have h := linear_bit_achieves_compress_empty.mp (ordered_parity_linear_bit_batch_upper (a := a) hm)
  have he : positiveWidths (fun _ => m) 1 = positiveWidths width r := by
    rw [hwidth]
    by_cases hm : m = 0 <;> simp [positiveWidths, hm, List.ofFn_succ]
  rw [he] at h
  exact h

/-- The finite hybrid gap and the genuine Deutsch construction give the
exact query threshold at the stated replacement accuracy. -/
theorem hidden_exact_single_batch_iff {a marks r m tests directBudget : Nat}
    {width : Nat → Nat} (ha : a % 2 = 1) (hmarks : 0 < marks) (htests : 1 ≤ tests)
    (hwidth : positiveWidths width r = if m = 0 then [] else [m])
    (hloss : hiddenReplacementLoss marks width r tests directBudget < 1 / (4 * (a : ℝ) ^ 2)) :
    HiddenAchieves a marks width r tests directBudget 1 ↔ (a + 1) / 2 ≤ m :=
  ⟨hidden_exact_single_batch_lower ha hmarks hwidth hloss, hidden_exact_single_batch_upper htests hwidth⟩

/-- In the exponential b = 8q family the exact one-batch threshold is
eventually two to the q−1, throughout the stated polynomial resource range. -/
theorem binary_hidden_exact_single_batch_iff_eventually (d : Nat) :
    ∀ᶠ q : Nat in atTop, ∀ (r m tests directBudget : Nat) (width : Nat → Nat),
      positiveWidths width r = (if m = 0 then [] else [m]) →
      1 ≤ tests →
      (tests : ℝ) ≤ ((q : ℝ) + 1) ^ d →
      (directBudget : ℝ) ≤ ((m : ℝ) + 1) * ((q : ℝ) + 1) ^ d →
      (HiddenAchieves (2 ^ q - 1) (2 ^ (8 * q)) width r tests directBudget 1 ↔
        2 ^ (q - 1) ≤ m) := by
  filter_upwards [eventually_ge_atTop 1, binary_hidden_exact_single_batch_eventually d] with q hq hlo
  intro r m tests directBudget width hwidth htest htests hdirect
  refine ⟨hlo r m tests directBudget width hwidth htests hdirect, fun hm => ?_⟩
  apply hidden_exact_single_batch_upper htest hwidth
  have hc : ((2 : Nat) ^ q - 1 + 1) / 2 = 2 ^ (q - 1) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    have hp : 1 ≤ (2 : Nat) ^ (n + 1) := Nat.succ_le_of_lt (pow_pos (by decide) _)
    rw [Nat.sub_add_cancel hp, pow_succ, Nat.succ_sub_one]
    omega
  rwa [hc]

end NPOracle.OrderedWitness
