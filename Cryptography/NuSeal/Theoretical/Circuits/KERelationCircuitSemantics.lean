import Theoretical.Primitives.KEStatementEncodingArithmetic
import Theoretical.Source.SourceCircuit

/-! # Signed modular rows for the raw KE NAND checker -/
namespace NuSeal.KERelationCircuit
open KEStatementEncoding NandArithmetic SourceCircuitSemantics
open scoped BigOperators

/-- Split a signed dot product into two nonnegative exact sums. -/
def signedSum {k : Nat} (a m : Fin k → Nat) (s : Fin k → Bool) (negative : Bool) : Nat :=
  ∑ j, if s j = negative then a j * m j else 0

theorem signed_dot_split {k : Nat} (a m : Fin k → Nat) (s : Fin k → Bool) :
    (∑ j, (a j : Int) * (if s j then -(m j : Int) else (m j : Int))) =
      (signedSum a m s false : Int) - (signedSum a m s true : Int) := by
  simp only [signedSum, Nat.cast_sum, Nat.cast_ite, Nat.cast_mul, Nat.cast_zero,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases s j <;> simp

theorem signed_mod_iff (q P N T : Nat) :
    Int.ModEq (q : Int) ((P : Int) - (N : Int)) (T : Int) ↔
      P % q = (N+T) % q := by
  have he : Int.ModEq (q : Int) ((P : Int) - (N : Int)) (T : Int) ↔
      Int.ModEq (q : Int) (P : Int) ((N+T : Nat) : Int) := by
    rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
    simp only [Nat.cast_add]
    have h : (T : Int) - ((P : Int) - (N : Int)) = (N : Int) + T - P := by ring
    rw [h]
  rw [he, Int.natCast_modEq_iff]
  rfl

/-- Raw fields and magnitudes remain bounded even for malformed encodings. -/
theorem signedSum_lt {k aWidth mWidth w : Nat} (a m : Fin k → Nat)
    (s : Fin k → Bool) (negative : Bool)
    (ha : ∀ j, a j < 2 ^ aWidth) (hm : ∀ j, m j < 2 ^ mWidth)
    (hw : aWidth + mWidth + k ≤ w) : signedSum a m s negative < 2 ^ w := by
  apply sum_lt_pow_width _ (b := aWidth+mWidth) _ hw
  intro j
  split
  · rw [pow_add]
    exact Nat.mul_lt_mul'' (ha j) (hm j)
  · positivity

end NuSeal.KERelationCircuit
