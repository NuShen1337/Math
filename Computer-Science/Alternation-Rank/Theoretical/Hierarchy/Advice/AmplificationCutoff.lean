import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace NPOracle

private theorem square_error_decreases (k : Nat) (large : 17 ≤ k) :
    ((k + 1 : Nat) : ℝ) ^ 2 * (8 / 9 : ℝ) ^ (k + 1) ≤ (k : ℝ) ^ 2 * (8 / 9 : ℝ) ^ k := by
  have h : (17 : ℝ) ≤ (k : ℝ) := by exact_mod_cast large
  have product : 0 ≤ ((k : ℝ) - 17) * ((k : ℝ) + 1) := mul_nonneg (by linarith) (by positivity)
  have slope : ((k : ℝ) + 1)^2 * (8 / 9 : ℝ) ≤ (k : ℝ)^2 := by nlinarith [product]
  rw [pow_succ, Nat.cast_add, Nat.cast_one]
  calc
    _ = (((k : ℝ) + 1)^2 * (8 / 9 : ℝ)) * (8 / 9 : ℝ)^k := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right slope (by positivity)

/-- The threshold for the amplified translate cover can be fixed before
choosing the number of random bits or the adaptive SAT computation. -/
theorem amplify_explicit_cutoff (k : Nat) (large : 100 ≤ k) :
    (k : ℝ)^2 * (8 / 9 : ℝ)^k < 1 / 3 := by
  have base : (100 : ℝ)^2 * (8 / 9 : ℝ)^(100 : Nat) < 1 / 3 := by norm_num
  obtain ⟨more, rfl⟩ := Nat.exists_eq_add_of_le large
  induction more with
  | zero => simpa only [Nat.add_zero, Nat.cast_ofNat] using base
  | succ n ih =>
    rw [Nat.add_succ]
    exact (square_error_decreases (100 + n) (by omega)).trans_lt (ih (Nat.le_add_right _ _))

end NPOracle
