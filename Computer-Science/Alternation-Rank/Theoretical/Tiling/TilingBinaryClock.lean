import Theoretical.Tiling.TilingBinaryClockModel

namespace NPOracle.GridTiling.TapeMachine.BinaryClock

theorem value_increment (bits : List Bool) : value (increment bits) = value bits + 1 := by
  induction bits with
  | nil => rfl
  | cons bit tail ih =>
    cases bit <;> simp only [increment, value, Bool.toNat_false, Bool.toNat_true] <;> omega

theorem ones_increment (bits : List Bool) :
    ones (increment bits) + carryLength bits = ones bits + 1 := by
  induction bits with
  | nil => rfl
  | cons bit tail ih =>
    cases bit <;> simp only [increment, ones, carryLength, Bool.toNat_false, Bool.toNat_true] <;> omega

theorem digitsAfter_value (k : Nat) : value (digitsAfter k) = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [digitsAfter, value_increment, ih]

theorem elapsed_formula (k : Nat) : elapsed k + 2 * ones (digitsAfter k) = 4 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have step := ones_increment (digitsAfter k)
    simp only [elapsed, digitsAfter, incrementTime]
    omega

private theorem ones_le_value (bits : List Bool) : ones bits ≤ value bits := by
  induction bits with
  | nil => exact Nat.le_refl 0
  | cons bit tail ih => simp only [ones, value]; omega

theorem elapsed_bounds (k : Nat) : 2 * k + 1 ≤ elapsed k ∧ elapsed k ≤ 4 * k + 1 := by
  have h := elapsed_formula k
  have few := (ones_le_value (digitsAfter k)).trans_eq (digitsAfter_value k)
  omega

end NPOracle.GridTiling.TapeMachine.BinaryClock
