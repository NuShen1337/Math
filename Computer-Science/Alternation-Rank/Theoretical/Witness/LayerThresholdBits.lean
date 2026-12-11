import Theoretical.Witness.LayerThresholdBitsModel
import Theoretical.Machines.Core.BinaryWord

namespace NPOracle.OracleDiagonal.LayerThresholdBits

open BinaryWord

theorem subtract_length (width : Nat) (borrow : Bool) (bits : List Bool) :
    (subtract width borrow bits).digits.length = width := by
  induction width generalizing borrow bits with
  | zero => rfl
  | succ n ih => simp only [subtract, List.length_cons, ih]

theorem subtract_high (width : Nat) (borrow : Bool) (bits : List Bool) :
    (subtract width borrow bits).high = bits.drop width := by
  induction width generalizing borrow bits with
  | zero => rfl
  | succ n ih =>
    rw [subtract, ih]
    cases bits <;> simp

private theorem split_digit (bits : List Bool) :
    littleValue bits = 2 * littleValue bits.tail + (bits.headD false).toNat := by
  cases bits with
  | nil => rfl
  | cons b rest => cases b <;> rfl

private theorem balance_digit (bit borrow : Bool) :
    (bit != borrow).toNat + borrow.toNat = bit.toNat + 2 * (borrow && !bit).toNat := by
  cases bit <;> cases borrow <;> decide

theorem subtract_balance (width : Nat) (borrow : Bool) (bits : List Bool) :
    let r := subtract width borrow bits
    littleValue r.digits + 2 ^ width * littleValue r.high + borrow.toNat =
      littleValue bits + 2 ^ width * r.borrow.toNat := by
  induction width generalizing borrow bits with
  | zero => simp [subtract, littleValue]
  | succ n ih =>
    let b := bits.headD false
    let carry := borrow && !b
    let tail := subtract n carry bits.tail
    change littleValue ((b != borrow) :: tail.digits) + 2 ^ (n + 1) * littleValue tail.high + borrow.toNat =
      littleValue bits + 2 ^ (n + 1) * tail.borrow.toNat
    have recursive := ih carry bits.tail
    change littleValue tail.digits + 2 ^ n * littleValue tail.high + carry.toNat =
      littleValue bits.tail + 2 ^ n * tail.borrow.toNat at recursive
    rw [split_digit ((b != borrow) :: tail.digits), split_digit bits, pow_succ]
    change 2 * littleValue tail.digits + (b != borrow).toNat + 2 ^ n * 2 * littleValue tail.high + borrow.toNat =
      2 * littleValue bits.tail + b.toNat + 2 ^ n * 2 * tail.borrow.toNat
    have hd := balance_digit b borrow
    calc
      _ = 2 * (littleValue tail.digits + 2 ^ n * littleValue tail.high) + ((b != borrow).toNat + borrow.toNat) := by ring
      _ = 2 * (littleValue tail.digits + 2 ^ n * littleValue tail.high + carry.toNat) + b.toNat := by rw [hd]; ring
      _ = _ := by rw [recursive]; ring

theorem high_zero_iff (width : Nat) (b : Bool) (bits : List Bool) :
    littleValue (subtract width b bits).high = 0 ↔ littleValue bits < 2 ^ width := by
  rw [subtract_high]
  have full : littleValue bits = littleValue (bits.take width) + 2 ^ (bits.take width).length * littleValue (bits.drop width) :=
    (congrArg littleValue (List.take_append_drop width bits)).symm.trans (little_append _ _)
  constructor
  · intro h
    rw [full, h, Nat.mul_zero, Nat.add_zero]
    exact (little_bound _).trans_le (Nat.pow_le_pow_right (by decide) (by simp))
  · intro state
    by_contra! h
    have long : width ≤ bits.length := by
      by_contra! short
      rw [List.drop_eq_nil_of_le short.le] at h
      exact h rfl
    have length : (bits.take width).length = width := by simp [Nat.min_eq_left long]
    rw [full, length] at state
    have pos : 0 < littleValue (bits.drop width) := Nat.zero_lt_of_ne_zero h
    have le := Nat.le_mul_of_pos_right (2 ^ width) pos
    omega

theorem predecessor (width : Nat) (bits : List Bool) (range : ThresholdEncoding.readNat bits < 2 ^ width) :
    let r := subtract width true bits.reverse
    (r.borrow = true ↔ ThresholdEncoding.readNat bits = 0) ∧
    (r.borrow = false → r.digits.reverse = List.ofFn (binaryTranscript width (ThresholdEncoding.readNat bits - 1))) := by
  let r := subtract width true bits.reverse
  let cut := ThresholdEncoding.readNat bits
  have hb : littleValue bits.reverse = cut := (readNat_little bits).symm
  have high := (high_zero_iff width true bits.reverse).mpr (hb ▸ range)
  have bal := subtract_balance width true bits.reverse
  change littleValue r.digits + 2 ^ width * littleValue r.high + 1 = littleValue bits.reverse + 2 ^ width * r.borrow.toNat at bal
  change littleValue r.high = 0 at high
  rw [high, hb, Nat.mul_zero, Nat.add_zero] at bal
  have small := little_bound r.digits
  have size : r.digits.length = width := subtract_length width true bits.reverse
  rw [size] at small
  have pos : 0 < 2 ^ width := Nat.two_pow_pos _
  change (r.borrow = true ↔ cut = 0) ∧
    (r.borrow = false → r.digits.reverse = List.ofFn (binaryTranscript width (cut - 1)))
  refine ⟨?_, fun yes => ?_⟩
  · constructor
    · intro yes
      simp only [yes, Bool.toNat_true, Nat.mul_one] at bal
      omega
    · intro zero
      cases eq : r.borrow
      · simp only [eq, zero, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at bal
        omega
      · rfl
  · simp only [yes, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at bal
    have len : r.digits.reverse.length = width := by simp [size]
    let transcript : Transcript width := fun i => r.digits.reverse[i.val]'(by rw [len]; exact i.isLt)
    have word : List.ofFn transcript = r.digits.reverse := by
      apply List.ext_getElem
      · simp [len]
      · intro i a b
        simp [transcript]
    have value : binaryValue transcript = cut - 1 := by
      rw [← ThresholdEncoding.readNat_ofFn, word, readNat_little, List.reverse_reverse]
      omega
    rw [← word, ← value, encode_binaryValue]

end NPOracle.OracleDiagonal.LayerThresholdBits
