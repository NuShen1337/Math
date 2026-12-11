import Theoretical.Source.SourceCircuitSemantics
import Theoretical.Source.SourceCircuitChecks

/-! # Uniform, raw-input bounds for source-circuit arithmetic

All accumulators fit the common width `2 * magnitudeWidth B + r * d + r + 2`.
The proofs concern every Boolean assignment, including rejected noncanonical
encodings, and impose no restriction on the integer selection matrix.
-/
namespace NuSeal.SourceCircuitSemantics
open NandArithmetic SourceEncoding
open scoped BigOperators

/-- Squaring a bounded unsigned word doubles its sufficient bit width. -/
theorem sq_lt_two_pow_twice {a b : Nat} (h : a < 2 ^ b) :
    a ^ 2 < 2 ^ (2 * b) := by
  simpa only [← pow_mul, Nat.mul_comm b 2] using
    (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0))

theorem coefficientMagnitude_lt_workWidth {r d B : Nat}
    (x : Fin (SourceEncoding.bitLength r d B) → Bool) (i : Fin r) (k : Fin d) :
    coefficientMagnitude x i k < 2 ^ (2 * magnitudeWidth B + r * d + r + 2) := by
  exact lt_of_lt_of_le (coefficientMagnitude_lt x i k)
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem radius_lt_workWidth (r d B : Nat) :
    B < 2 ^ (2 * magnitudeWidth B + r * d + r + 2) := by
  exact lt_of_lt_of_le (radius_lt_two_pow_width B)
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem thresholdNat_lt_workWidth (r d B F : Nat) :
    thresholdNat B F < 2 ^ (2 * magnitudeWidth B + r * d + r + 2) := by
  exact lt_of_le_of_lt (thresholdNat_le B F)
    (lt_of_lt_of_le (sq_lt_two_pow_twice (radius_lt_two_pow_width B))
      (Nat.pow_le_pow_right (by decide) (by omega)))

theorem positiveRowSum_lt_workWidth {r d t B : Nat} (S : Fin t → Fin r → Int)
    (x : Fin (SourceEncoding.bitLength r d B) → Bool) (j : Fin t) (k : Fin d) :
    positiveRowSum S x j k < 2 ^ (2 * magnitudeWidth B + r * d + r + 2) := by
  unfold positiveRowSum
  apply sum_lt_pow_width (b := magnitudeWidth B)
  · intro i
    split_ifs
    · exact coefficientMagnitude_lt x i k
    · positivity
  · omega

/-- Adding the constant right-hand side still fits, including when `B = 0`. -/
theorem negativeRowSum_rhs_lt_workWidth {r d t B : Nat} (S : Fin t → Fin r → Int)
    (x : Fin (SourceEncoding.bitLength r d B) → Bool) (j : Fin t) (k : Fin d) :
    negativeRowSum S x j k + (if k.val = 0 then 1 else 0) <
      2 ^ (2 * magnitudeWidth B + r * d + r + 2) := by
  let v : Fin (r + 1) → Nat := Fin.lastCases (if k.val = 0 then 1 else 0)
    (fun i => if S j i = 1 ∧ signBit x i k = true then coefficientMagnitude x i k else 0)
  have hv : ∀ i, v i < 2 ^ (magnitudeWidth B + 1) := by
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [v, Fin.lastCases_last]
      have hpos : 0 < 2 ^ magnitudeWidth B := by positivity
      have hp : 1 < 2 ^ (magnitudeWidth B + 1) := by rw [pow_succ]; omega
      split_ifs <;> omega
    · simp only [v, Fin.lastCases_castSucc]
      split_ifs
      · exact lt_of_lt_of_le (coefficientMagnitude_lt x i k)
          (Nat.pow_le_pow_right (by decide) (by omega))
      · positivity
  have hs := sum_lt_pow_width v hv
    (show magnitudeWidth B + 1 + (r + 1) ≤
      2 * magnitudeWidth B + r * d + r + 2 by omega)
  simpa only [Fin.sum_univ_castSucc, v, Fin.lastCases_castSucc,
    Fin.lastCases_last, negativeRowSum] using hs

/-- The negative accumulator itself fits as a consequence of the stronger bound. -/
theorem negativeRowSum_lt_workWidth {r d t B : Nat} (S : Fin t → Fin r → Int)
    (x : Fin (SourceEncoding.bitLength r d B) → Bool) (j : Fin t) (k : Fin d) :
    negativeRowSum S x j k < 2 ^ (2 * magnitudeWidth B + r * d + r + 2) := by
  exact lt_of_le_of_lt (Nat.le_add_right _ _) (negativeRowSum_rhs_lt_workWidth S x j k)

theorem coefficientMagnitude_sq_lt {r d B : Nat}
    (x : Fin (SourceEncoding.bitLength r d B) → Bool) (i : Fin r) (k : Fin d) :
    coefficientMagnitude x i k ^ 2 < 2 ^ (2 * magnitudeWidth B) :=
  sq_lt_two_pow_twice (coefficientMagnitude_lt x i k)

/-- Every raw-input squared norm fits; canonicality is unnecessary. -/
theorem normSqNat_lt_workWidth {r d B : Nat}
    (x : Fin (SourceEncoding.bitLength r d B) → Bool) :
    normSqNat x < 2 ^ (2 * magnitudeWidth B + r * d + r + 2) := by
  by_cases hr : r = 0
  · subst r
    simp [normSqNat]
  · have hd : d ≤ r * d := Nat.le_mul_of_pos_left d (Nat.pos_of_ne_zero hr)
    unfold normSqNat
    apply sum_lt_pow_width (b := 2 * magnitudeWidth B + d)
    · intro i
      exact sum_lt_pow_width (fun k => coefficientMagnitude x i k ^ 2)
        (coefficientMagnitude_sq_lt x i) (by omega)
    · omega

end NuSeal.SourceCircuitSemantics
