import Paper.PathWeightClockTable
import Paper.DerivedClock
import Theoretical.Hierarchy.Field.BinarySumClock

namespace NPOracle.RankTruncation.Uniform

open BitEmit ProjectionBucket WeightTable

variable {A : Type} {s : A → List Bool} {D : A → Program} (M : Uniform s D)
  {X : Type} {t : X → List Bool} (u : X → A) (src : Writes t (fun x => s (u x)))
  (i : ∀ x, Fin (D (u x)).q) (hi : Counts t (fun x => (i x).val))

include M src hi

private theorem next_weight (r : X → Nat)
    (old : Writes t (fun x => List.ofFn (pack (WeightTable.step (D (u x)).graph (r x))))) :
    Writes t (fun x => lowBits (D (u x)).q (WeightTable.step (D (u x)).graph (r x+1) (i x))) := by
  let q := fun x => (D (u x)).q
  have len : Counts t q := M.q.pull u src
  have col := Counts.column t q
  have edge := M.derived_check (fun z : Rows q => u z.1) (src.row q)
    (fun z => i z.1) (fun z => z.2) (hi.row q) col
  have val := WeightTable.read (len.row q) (old.row q) (fun z => z.2) col
  let f := fun x (j : Fin (q x)) => indicator (Derived (D (u x)).graph (i x) j)
    (WeightTable.step (D (u x)).graph (r x) j)
  have parts : Writes (rowInput t q) (fun z => lowBits (q z.1) (f z.1 z.2)) := by
    refine (Writes.branch edge val (zero_writer (len.row q))).eq fun z => ?_
    by_cases h : Derived (D (u z.1)).graph (i z.1) z.2 <;> simp [f,indicator,h]
  have one : Writes t (fun x => lowBits (q x) 1) := by
    simpa using two_pow_writer len (Counts.constant _ 0)
  exact sum_writer len one (total_writer len len f parts)

/-- A q-by-q bit table suffices throughout. Every update preserves the low
q bits because each summand is selected independently of its weight. -/
theorem weight_writer :
    Writes t (fun x => lowBits (D (u x)).q (pathWeight (D (u x)).graph (i x))) := by
  let q := fun x => (D (u x)).q
  let v := fun x r => List.ofFn (pack (WeightTable.step (D (u x)).graph r))
  have len : Counts t q := M.q.pull u src
  have final : Writes t (fun x => v x (q x)) := by
    refine Writes.boundedSteps len (len.mul len) v ?_ ?_ (fun _ _ _ => by simp [v,q])
    · exact WeightTable.write (f := fun x => WeightTable.step (D (u x)).graph 0)
        len (zero_writer (len.row q))
    · intro l input _ old
      let width := fun z : Rows q => q z.1
      have h := len.pull Sigma.fst input
      refine WeightTable.write (f := fun z : Rows q => WeightTable.step (D (u z.1)).graph (z.2.val+1)) h ?_
      exact M.next_weight (fun a : Rows width => u a.1.1)
        ((src.pull Sigma.fst input).row width) (fun a => a.2)
        (Counts.column l width) (fun a => a.1.2.val) (old.row width)
  refine (WeightTable.read (f := fun x => WeightTable.step (D (u x)).graph (q x)) len final i hi).eq
    fun x => ?_
  rw [settled _ _ _ (Nat.sub_le _ _)]

end NPOracle.RankTruncation.Uniform
