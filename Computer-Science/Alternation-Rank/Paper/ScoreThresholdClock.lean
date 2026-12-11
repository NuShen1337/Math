import Paper.ScoreRecord
import Paper.ScoreWidth
import Paper.ScoreCompare
import Theoretical.Hierarchy.Field.BinarySumClock
import Paper.PathWeightClock

namespace NPOracle.RankTruncation.Uniform

open BitEmit ProjectionBucket

variable {A X : Type} {s : A → List Bool} {D : A → Program} (M : Uniform s D)
  {t : X → List Bool} (u : X → A) (src : Writes t (fun x => s (u x)))
  (e : ∀ x, Transcript (D (u x)).recordBits) (he : Writes t (fun x => List.ofFn (e x)))

include M src he

theorem score_writer : Writes t (fun x => lowBits (D (u x)).q
    (score (pathWeight (D (u x)).graph) ((D (u x)).recordVector (e x)))) := by
  let q := fun x => (D (u x)).q
  have hq : Counts t q := M.q.pull u src
  have col := Counts.column t q
  have bit := Tests.digit (f := fun z : Rows q => (D (u z.1)).recordVector (e z.1))
    ((M.record_vector u src e he).row q) (fun z => z.2) col
  have value := M.weight_writer (fun z : Rows q => u z.1) (src.row q) (fun z => z.2) col
  unfold score
  apply total_writer hq hq
  refine (Writes.branch bit value (zero_writer (hq.row q))).eq fun z => ?_
  split <;> rfl

/-- Scores fit in q bits. Widen before comparing so a threshold larger
than the entire score range cannot wrap around. -/
theorem threshold_check {i : X → Nat} (hi : Counts t i) :
    Checks t (fun x => i x ≤ score (pathWeight (D (u x)).graph)
      ((D (u x)).recordVector (e x))) := by
  let q := fun x => (D (u x)).q
  let v := fun x => score (pathWeight (D (u x)).graph) ((D (u x)).recordVector (e x))
  have fit (x) : v x < 2 ^ q x := score_width _ _
  have wide := (M.q.pull u src).add hi
  have left := lowBits_of_counts wide hi
  have right := lowBits_resize wide (M.score_writer u src e he) fit
  have li (x) : i x < 2 ^ (q x + i x) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  have rv (x) : v x < 2 ^ (q x + i x) :=
    (fit x).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  exact (lowBits_le left right li rv).check fun _ => decide_eq_true_iff

end NPOracle.RankTruncation.Uniform
