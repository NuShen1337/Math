import Paper.NegativePPModel
import Paper.NegativeSharp
import Theoretical.Hierarchy.Toda.TodaSharpBitInput

namespace NPOracle.NegativeSharp

open BitEmit ProjectionBucket BitOracleCount

private theorem decode_get (w : List Bool) : decode w = binaryValue w.get := by
  simpa using decode_transcript w.get

theorem decode_bound (w : List Bool) : decode w < 2 ^ w.length := by
  rw [decode_get]
  exact binary_bound _

/-- The extra bit preserves the carry even when the transcript consists
entirely of ones or has width zero. -/
theorem increment_compare {X : Type} {s u : X → List Bool} {n : X → Nat}
    (hn : Counts s n) (v : ∀ x, Transcript (n x))
    (hv : Writes s (fun x => List.ofFn (v x))) (hu : Writes s u)
    (fit : ∀ x, (u x).length ≤ n x) :
    Tests s (fun x => decide (decode (u x) = 0)) ∧
    Tests s (fun x => decide (decode (u x) ≤ binaryValue (v x) + 1)) := by
  have cut : Writes s (fun x => lowBits (u x).length (decode (u x))) := by
    refine (hu.map BitEmit.reverse).eq fun x => ?_
    rw [← bits,decode_get,encode_binaryValue]
    simp
  have val : Writes s (fun x => lowBits (n x) (binaryValue (v x))) := by
    refine (hv.map BitEmit.reverse).eq fun x => ?_
    rw [← bits,encode_binaryValue]
  have wide := hn.add (Counts.constant s 1)
  have left := lowBits_resize wide cut (fun x => decode_bound (u x))
  have right := sum_writer wide (lowBits_resize wide val (fun x => binary_bound (v x)))
    (lowBits_of_counts wide (Counts.constant s 1))
  have bound (x) : decode (u x) < 2 ^ (n x + 1) :=
    Nat.lt_of_lt_of_le (decode_bound _) (Nat.pow_le_pow_right (by decide)
      (Nat.le_succ_of_le (fit x)))
  refine ⟨lowBits_eq left (zero_writer wide) bound (fun _ => by positivity),
    lowBits_le left right bound ?_⟩
  intro x
  rw [pow_succ]
  have := binary_bound (v x)
  omega

end NPOracle.NegativeSharp
