import Theoretical.Rank.KrentelReplay
import Paper.NegativeSharp
import Paper.ScoreRecord
import Theoretical.Machines.Core.HistoryCompiler

namespace NPOracle.Krentel

open BitEmit BitOracleTime BitOracleReplay ProjectionBucket RankTruncation
  TodaExistential.Timed SATQueryCertificate BitQuerySubstitution

variable {X : Type} {s w : X → List Bool} {n b : X → Nat}

theorem padded_writer (M : Machine) (hw : Writes s w) (hb : Counts s b)
    (x : ∀ a, Transcript (n a)) (hx : Writes s (fun a => List.ofFn (x a))) :
    Writes s (fun a => List.ofFn (padded M (w a) (b a) (x a))) := by
  have data := answers_writer M hw hx
  apply Writes.digits hb
  exact (data.row b).bit (Counts.column s b)

theorem above_writer (hb : Counts s b) (x : ∀ a, Transcript (b a))
    (hx : Writes s (fun a => List.ofFn (x a))) (i : ∀ a, Fin (2^b a))
    (hi : Counts s (fun a => (i a).val)) :
    Checks s (fun a => (i a).val < binaryValue (x a)) := by
  have bits : Writes s (fun a => lowBits (b a) (binaryValue (x a))) := by
    refine (hx.map BitEmit.reverse).eq fun a => ?_
    rw [← NegativeSharp.bits,encode_binaryValue]
  exact (lowBits_lt (lowBits_of_counts hb hi) bits (fun a => (i a).isLt)
    (fun _ => binary_bound _)).check fun _ => decide_eq_true_iff

end NPOracle.Krentel
