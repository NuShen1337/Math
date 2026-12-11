import Theoretical.Tiling.TilingCounterSideWordModel
import Theoretical.Tiling.TilingBinaryClockInput
import Theoretical.Machines.Core.BinaryWord

namespace NPOracle.GridTiling.TapeMachine.BinaryClock

open BinaryWord

private theorem little_value (bits : List Bool) : littleValue bits = value bits := by
  induction bits with
  | nil => rfl
  | cons b bits ih => cases b <;> simp [littleValue, value, ih, Nat.add_comm]

private theorem ones_append (a b : List Bool) : ones (a ++ b) = ones a + ones b := by
  induction a with
  | nil => simp [ones]
  | cons bit tail ih => simp only [List.cons_append, ones, ih, Nat.add_assoc]

theorem ones_reverse (bits : List Bool) : ones bits.reverse = ones bits := by
  induction bits with
  | nil => rfl
  | cons bit tail ih => simp [List.reverse_cons, ones_append, ih, ones, Nat.add_comm]

private theorem ones_le (bits : List Bool) : ones bits ≤ value bits := by
  induction bits with
  | nil => exact Nat.le_refl 0
  | cons bit tail ih => simp only [ones, value]; omega

theorem settle_side_exact (digits marks : List Bool) (enough : ones marks ≤ littleValue digits) :
    ∃ output, settleSide digits marks = some output ∧ output.length = digits.length ∧
      littleValue output + ones marks = littleValue digits := by
  induction marks generalizing digits with
  | nil => exact ⟨digits, rfl, rfl, rfl⟩
  | cons bit marks ih =>
    cases bit
    · have fit : ones marks ≤ littleValue digits := by simpa [ones, Bool.toNat] using enough
      obtain ⟨output, eq, size, value⟩ := ih digits fit
      exact ⟨output, eq, size, by simpa [ones, Bool.toNat] using value⟩
    · have positive : 0 < littleValue digits := by
        simp only [ones, Bool.toNat_true] at enough
        omega
      cases hd : decrement digits with
      | none => exact False.elim ((Nat.ne_of_gt positive) ((decrement_none digits).mp hd))
      | some d =>
        have bound := decrement_some hd
        have fit : ones marks ≤ littleValue d := by simp only [ones, Bool.toNat_true] at enough; omega
        obtain ⟨output, eq, size, value⟩ := ih d fit
        refine ⟨output, by simp [settleSide, hd, eq], size.trans bound.1, ?_⟩
        simp only [ones, Bool.toNat_true]
        omega

theorem counter_side_word_exact (bits : List Bool) :
    ∃ word, counterSideWord bits = some word ∧ word.length = bits.length + 3 ∧
      ThresholdEncoding.readNat word = payloadTime bits + 3 := by
  let digits := initialSideDigits bits
  have initial : littleValue digits = 2 * payloadNumber bits + 1 := by
    rw [little_value]
    change 1 + 2 * payloadNumber bits = 2 * payloadNumber bits + 1
    omega
  have enough : ones bits.reverse ≤ littleValue digits := by
    rw [ones_reverse, initial, payload_number_formula]
    calc
      _ ≤ value bits := ones_le bits
      _ ≤ 2 ^ bits.length + value bits := Nat.le_add_left _ _
      _ ≤ _ := by have := Nat.zero_le (2 ^ bits.length + value bits); omega
  obtain ⟨output, eq, size, amount⟩ := settle_side_exact digits bits.reverse enough
  refine ⟨output.reverse ++ [false], ?_, ?_, ?_⟩
  · simp [counterSideWord, digits, eq]
  · simp [size, digits, initialSideDigits, Nat.add_assoc]
  · have measured := payload_time_formula bits
    rw [payload_number_formula] at initial
    simp only [ones_reverse] at amount
    simp only [ones_append, ones, Bool.toNat_true, Nat.add_zero] at measured
    have read : ThresholdEncoding.readNat (output.reverse ++ [false]) = 2 * littleValue output := by
      rw [show output.reverse ++ [false] = (false :: output).reverse by simp, readNat_little]
      simp [littleValue]
    omega

end NPOracle.GridTiling.TapeMachine.BinaryClock
