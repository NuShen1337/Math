import Paper.ScoreMachine

namespace NPOracle.ScoreMachine

open RankTruncation BitEmit BitOracleTime RawSATBatch AdaptiveSATBlocks

open TodaExistential.Timed

variable {c m : Polynomial Nat} {D : Family c.eval} (g : Output c m D) (p : Polynomial Nat)
open ProjectionBucket

theorem fits_clock (clock : Clocked D) {X : Type} {s : X → List Bool}
    (u : X → Sample c.eval) (src : Writes s (fun x => seed c.eval (u x)))
    {i : X → Nat} (hi : Counts s i) :
    Tests s (fun x => decide (total (pathWeight (D (u x).1 (u x).2).graph) ≤ i x)) := by
  let B := fun a : Sample c.eval => D a.1 a.2
  have M : Uniform (seed c.eval) B := clock
  let q := fun x => (B (u x)).q
  have hq : Counts s q := M.q.pull u src
  let v := fun x => pathWeight (B (u x)).graph
  have vals := M.weight_writer (fun z : Rows q => u z.1) (src.row q) (fun z => z.2)
    (Counts.column s q)
  have weight := total_writer hq hq v vals
  have fit (x) : total (v x) < 2^q x := weight_width (pathWeight_equation _)
  have wide := hq.add hi
  exact lowBits_le (lowBits_resize wide weight fit) (lowBits_of_counts wide hi)
    (fun x => (fit x).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))
    (fun x => Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)))

/-- On a tape whose weight exceeds the cap, emit a failure flag.
Otherwise the leading success flag is followed by the entire output. -/
theorem capped (clock : Clocked D) (out : OutputClock g) (valid : Valid D) :
    ∃ O, InNP O ∧ ∃ ask post,
      WordBatch c (size p m) ask post ∧
      ∀ w t, post w t (fun i => characteristic O (ask w t i)) =
        if total (pathWeight (D w t).graph) ≤ p.eval w.length then
          true :: List.ofFn (g w t (run (D w t).system)) else [false] := by
  obtain ⟨O,np,ho⟩ := np_queries g p clock out
  let ask := fun (w : List Bool) (t : Transcript (c.eval w.length)) (i : Fin (size p m w.length)) =>
    ThresholdEncoding.unary i.val ++ beforeInput w t
  refine ⟨O,np,ask,(fun w t r => if total (pathWeight (D w t).graph) ≤ p.eval w.length then
    true :: readout (p := p.eval w.length) (m := m.eval w.length) r else [false]),?_,?_⟩
  · have len := (Writes.input (id : List Bool → List Bool)).length
    have slots := ((len.eval p).add (Counts.constant _ 1)).mul
      ((len.eval m).add (Counts.constant _ 1))
    refine compile_words c (k := size p m) slots ask _ ?_ ?_
    · intro X s w t i hw ht hi
      exact hi.unary.append (hw.pair ht)
    · intro X s w t a hw ht ha
      have good := fits_clock clock (fun x => ⟨w x,t x⟩) (hw.pair ht) (hw.length.eval p)
      have data := readout_writer (hw.length.eval p) (hw.length.eval m) a ha
      refine (Writes.branch good ((Writes.fixed s [true]).append data) (Writes.fixed s [false])).eq ?_
      intro x
      simp
  intro w t
  dsimp only
  split
  · rename_i bound
    apply congrArg (List.cons true)
    let r := fun i => characteristic O (ask w t i)
    have le : value (D w t) ≤ p.eval w.length := (score_le_weight _ _).trans bound
    have h (i : Fin (p.eval w.length+1)) :
        readTable r i (0 : Fin (m.eval w.length+1)) = true ↔ i.val ≤ value (D w t) :=
      (ho w t i 0).trans (feasible _ _ (valid w t) i)
    refine (readout_eq (a := r) le h).trans (congrArg List.ofFn ?_)
    funext j
    exact Bool.eq_iff_iff.mpr ((ho w t _ j.succ).trans (optimal _ _ (valid w t) le j))
  · rfl

end NPOracle.ScoreMachine
