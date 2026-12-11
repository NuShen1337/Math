import Theoretical.Source.SourceEncoding
import Theoretical.Circuits.NandBitVector

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! # Exact natural-number semantics of the source-checking Boolean wires

These public bridges identify the little-endian NAND arithmetic interpretation
with the original sign/magnitude source encoding on every input assignment.
-/
namespace NuSeal.SourceCircuitSemantics
open NandArithmetic SourceEncoding RingEncoding
open scoped BigOperators

/-- Convert an unrestricted Boolean assignment to the exact source bit domain. -/
def toBinaryWord {n : Nat} (x : Fin n → Bool) : BinaryWord n :=
  fun i => boolToBit (x i)

@[simp] theorem bitToBool_toBinaryWord {n : Nat} (x : Fin n → Bool) (i : Fin n) :
    bitToBool (toBinaryWord x i) = x i := by simp [toBinaryWord]

@[simp] theorem toBinaryWord_bitToBool {n : Nat} (u : BinaryWord n) :
    toBinaryWord (fun i => bitToBool (u i)) = u := by
  funext i
  simp [toBinaryWord]

/-- The sign wire at the head of a coefficient's exact source-layout slot. -/
def signBit {r d B : Nat} (x : Fin (SourceEncoding.bitLength r d B) → Bool)
    (i : Fin r) (k : Fin d) : Bool := x (coefficientBitIndex i k 0)

/-- Original little-endian magnitude wires, with no padding or reinterpretation. -/
def magnitudeBits {r d B : Nat} (x : Fin (SourceEncoding.bitLength r d B) → Bool)
    (i : Fin r) (k : Fin d) : Fin (magnitudeWidth B) → Bool :=
  fun j => x (coefficientBitIndex i k j.succ)

def coefficientMagnitude {r d B : Nat} (x : Fin (SourceEncoding.bitLength r d B) → Bool)
    (i : Fin r) (k : Fin d) : Nat := wordValue (magnitudeBits x i k)

/-- Ripple arithmetic and the decoder's bitvector use the same little-endian value. -/
theorem wordValue_eq_bitVec {n : Nat} (x : Fin n → Bool) :
    wordValue x = (BitVec.ofBoolListLE (List.ofFn x)).toNat := by
  induction n with
  | zero => rw [List.ofFn_zero]; rfl
  | succ n ih =>
    rw [List.ofFn_succ]
    simp only [BitVec.ofBoolListLE, BitVec.toNat_concat]
    rw [← ih]
    simp [wordValue, bitValue, Bool.toNat, Nat.mul_comm, Nat.add_comm]

@[simp] theorem source_sign {r d B : Nat} (x : Fin (SourceEncoding.bitLength r d B) → Bool)
    (i : Fin r) (k : Fin d) :
    sign (coefficientBits (toBinaryWord x) i k) = signBit x i k := by
  simp [sign, coefficientBits, signBit]

@[simp] theorem source_magnitude {r d B : Nat} (x : Fin (SourceEncoding.bitLength r d B) → Bool)
    (i : Fin r) (k : Fin d) :
    magnitude (coefficientBits (toBinaryWord x) i k) = coefficientMagnitude x i k := by
  rw [coefficientMagnitude, wordValue_eq_bitVec]
  unfold magnitude
  have h : (fun j : Fin (magnitudeWidth B) =>
      bitToBool (coefficientBits (toBinaryWord x) i k j.succ)) = magnitudeBits x i k := by
    funext j
    simp [coefficientBits, magnitudeBits, toBinaryWord]
  rw [h]

theorem coefficientMagnitude_lt {r d B : Nat} (x : Fin (SourceEncoding.bitLength r d B) → Bool)
    (i : Fin r) (k : Fin d) : coefficientMagnitude x i k < 2 ^ magnitudeWidth B :=
  wordValue_lt _

@[simp] theorem source_decode {r d B : Nat} (x : Fin (SourceEncoding.bitLength r d B) → Bool)
    (i : Fin r) (k : Fin d) :
    decode B (toBinaryWord x) i k =
      if signBit x i k then -(coefficientMagnitude x i k : Int)
      else (coefficientMagnitude x i k : Int) := by
  simp [decode, decodeCoefficient]

/-- Nonnegative magnitudes selected by a binary row and a nonnegative sign. -/
def positiveRowSum {r d t B : Nat} (S : Fin t → Fin r → Int)
    (x : Fin (SourceEncoding.bitLength r d B) → Bool) (j : Fin t) (k : Fin d) : Nat :=
  ∑ i, if S j i = 1 ∧ signBit x i k = false then coefficientMagnitude x i k else 0

/-- Nonnegative magnitudes selected by a binary row and a negative sign. -/
def negativeRowSum {r d t B : Nat} (S : Fin t → Fin r → Int)
    (x : Fin (SourceEncoding.bitLength r d B) → Bool) (j : Fin t) (k : Fin d) : Nat :=
  ∑ i, if S j i = 1 ∧ signBit x i k = true then coefficientMagnitude x i k else 0

def normSqNat {r d B : Nat} (x : Fin (SourceEncoding.bitLength r d B) → Bool) : Nat :=
  ∑ i, ∑ k, coefficientMagnitude x i k ^ 2

def thresholdNat (B F : Nat) : Nat := B ^ 2 / (1 + F ^ 2)

@[simp] theorem thresholdNat_cast (B F : Nat) :
    (thresholdNat B F : Int) = threshold B F := by
  simp [thresholdNat, threshold, Int.natCast_ediv]

theorem thresholdNat_le (B F : Nat) : thresholdNat B F ≤ B ^ 2 := Nat.div_le_self _ _

@[simp] theorem normSqNat_cast {r d B : Nat} (x : Fin (SourceEncoding.bitLength r d B) → Bool) :
    (normSqNat x : Int) = magnitudeNormSq (toBinaryWord x) := by
  simp [normSqNat, magnitudeNormSq]

/-- Exact integer row evaluation is the difference of two natural accumulators. -/
theorem rowEval_eq_split {r d t B : Nat} (S : Fin t → Fin r → Int)
    (hS : BinaryMatrix S) (x : Fin (SourceEncoding.bitLength r d B) → Bool)
    (j : Fin t) (k : Fin d) :
    rowEval S (fun i => decode B (toBinaryWord x) i k) j =
      (positiveRowSum S x j k : Int) - (negativeRowSum S x j k : Int) := by
  simp only [rowEval, positiveRowSum, negativeRowSum, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_zero, ← Finset.sum_sub_distrib, source_decode]
  apply Finset.sum_congr rfl
  intro i _
  rcases hS j i with hi | hi <;>
    cases hs : signBit x i k <;> simp [hi]

/-- A split row equality uses natural addition, so subtraction never saturates. -/
theorem row_eq_iff_split {r d t B : Nat} (S : Fin t → Fin r → Int)
    (hS : BinaryMatrix S) (x : Fin (SourceEncoding.bitLength r d B) → Bool)
    (j : Fin t) (k : Fin d) :
    rowEval S (fun i => decode B (toBinaryWord x) i k) j = oneCoeffs d k ↔
      positiveRowSum S x j k = negativeRowSum S x j k +
        (if k.val = 0 then 1 else 0) := by
  rw [rowEval_eq_split S hS x j k]
  simp only [oneCoeffs]
  split_ifs <;> omega

/-- The source verifier on every raw Boolean assignment, expressed entirely
using the quantities computed by the concrete unsigned NAND arithmetic. -/
theorem sourceVerifier_iff {r d t : Nat} (B F : Nat) (S : Fin t → Fin r → Int)
    (hS : BinaryMatrix S) (x : Fin (SourceEncoding.bitLength r d B) → Bool) :
    sourceVerifier B F S (toBinaryWord x) = true ↔
      (∀ i k, coefficientMagnitude x i k ≤ B ∧
        (signBit x i k = true → coefficientMagnitude x i k ≠ 0)) ∧
      (∀ j k, positiveRowSum S x j k = negativeRowSum S x j k +
        (if k.val = 0 then 1 else 0)) ∧
      normSqNat x ≤ thresholdNat B F := by
  simp only [SourceEncoding.sourceVerifier, decide_eq_true_eq, Canonical,
    source_magnitude, source_sign, row_eq_iff_split S hS x]
  rw [← normSqNat_cast, ← thresholdNat_cast, Nat.cast_le]

end NuSeal.SourceCircuitSemantics
