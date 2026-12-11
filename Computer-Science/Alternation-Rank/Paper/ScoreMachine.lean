import Paper.ScoreMachineNP
import Paper.ScoreReadout
import Theoretical.Machines.Core.WordBatch

namespace NPOracle.ScoreMachine

open RankTruncation BitEmit BitOracleTime RawSATBatch AdaptiveSATBlocks

open TodaExistential.Timed

variable {c m : Polynomial Nat} {D : Family c.eval} (g : Output c m D) (p : Polynomial Nat)

/-- The feasibility column is shared among all output bits. The query
trace is fixed even for an oracle giving inconsistent answers. -/
theorem compile (clock : Clocked D) (out : OutputClock g) (valid : Valid D)
    (bound : ∀ w t, total (pathWeight (D w t).graph) ≤ p.eval w.length) :
    ∃ O, InNP O ∧ ∃ ask post,
      WordBatch c (size p m) ask post ∧
      ∀ w t, post w t (fun i => characteristic O (ask w t i)) =
        List.ofFn (g w t (run (D w t).system)) := by
  obtain ⟨O,np,ho⟩ := np_queries g p clock out
  let ask := fun (w : List Bool) (t : Transcript (c.eval w.length)) (i : Fin (size p m w.length)) =>
    ThresholdEncoding.unary i.val ++ beforeInput w t
  refine ⟨O,np,ask,(fun w _ r => readout (p := p.eval w.length) (m := m.eval w.length) r),?_,?_⟩
  · have len := (Writes.input (id : List Bool → List Bool)).length
    have slots := ((len.eval p).add (Counts.constant _ 1)).mul
      ((len.eval m).add (Counts.constant _ 1))
    refine compile_words c (k := size p m) slots ask _ ?_ ?_
    · intro X s w t i hw ht hi
      exact hi.unary.append (hw.pair ht)
    · intro X s w t a hw _ ha
      exact readout_writer (hw.length.eval p) (hw.length.eval m) a ha
  intro w t
  let r := fun i => characteristic O (ask w t i)
  have le : value (D w t) ≤ p.eval w.length :=
    (score_le_weight _ _).trans (bound w t)
  have h (i : Fin (p.eval w.length+1)) :
      readTable r i (0 : Fin (m.eval w.length+1)) = true ↔ i.val ≤ value (D w t) :=
    (ho w t i 0).trans (feasible _ _ (valid w t) i)
  refine (readout_eq (a := r) le h).trans (congrArg List.ofFn ?_)
  funext j
  exact Bool.eq_iff_iff.mpr ((ho w t _ j.succ).trans (optimal _ _ (valid w t) le j))

end NPOracle.ScoreMachine
