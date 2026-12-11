import Paper.ScoreGridBatch

namespace NPOracle.ScoreBatch

open BitEmit BitOracleTime RawSATBatch AdaptiveSATBlocks

open TodaExistential.Timed Polynomial ProjectionBucket ScoreGrid

variable {c n l : Polynomial Nat} (D : Family c n l) (k bits : Polynomial Nat)

/-- When every tape has a relative gap, a fixed geometric list recovers
the canonical bit on that tape. Its error is exactly the original error. -/
theorem grid_batch
    (pos : ∀ i, 0 < k.eval i)
    (grid : ∀ w t i, (D w t).cut i = threshold (k.eval w.length) i.val)
    (fit : ∀ w t y, (D w t).score y < 2^bits.eval w.length)
    (machine : ∀ {X : Type} {s : X → List Bool} (w : X → List Bool)
      (t : ∀ x, Transcript (c.eval (w x).length)) (y : ∀ x, Transcript (l.eval (w x).length)),
      Writes s w → Writes s (fun x => List.ofFn (t x)) → Writes s (fun x => List.ofFn (y x)) →
      Checks s (fun x => (D (w x) (t x)).certified (y x)) ∧
      Writes s (fun x => lowBits (bits.eval (w x).length) ((D (w x) (t x)).score (y x))) ∧
      Tests s (fun x => (D (w x) (t x)).out (y x)))
    (size : ∀ i, 2 * k.eval i * bits.eval i ≤ n.eval i)
    (L : List Bool → Prop) (canonical : (w : List Bool) → Transcript (c.eval w.length) → Bool)
    (margin : ∀ w t, let I := D w t
                     ∃ y bad, I.certified y ∧ I.score y + 1 < 2^bits.eval w.length ∧
                       (∀ x, I.certified x → I.out x ≠ canonical w t → I.score x < bad) ∧
                       k.eval w.length * bad + (I.score y+1) ≤ k.eval w.length * (I.score y+1))
    (err : ∀ w : List Bool, 3 * eventCount _ (fun t => canonical w t ≠ characteristic L w) ≤
      Fintype.card (Transcript (c.eval w.length))) :
    ∃ O, InNP O ∧ ∃ A : PolynomialSATBatchDecision,
      (∀ w : List Bool, ∃ e : Transcript (A.coins.eval w.length) ≃ Transcript (c.eval w.length),
        ∀ t, (A.batch w t).length = n.eval w.length * 3 ∧
          A.output (characteristic O) w t = canonical w (e t)) ∧
      ∀ w : List Bool, 3 * eventCount _ (fun t => A.output (characteristic O) w t ≠ characteristic L w)
        ≤ Fintype.card (Transcript (A.coins.eval w.length)) := by
  have clock : Clocked D := grid_clock D k bits pos grid fit machine
  obtain ⟨O,np,spec⟩ := oracle D clock
  let ask := fun (w : List Bool) (t : Transcript (c.eval w.length)) (i : Fin (n.eval w.length * 3)) =>
    ThresholdEncoding.unary i.val ++ beforeInput w t
  let finish := fun (w : List Bool) (_ : Transcript (c.eval w.length)) (r : Transcript (n.eval w.length*3)) =>
    found r true
  have built : ∃ A, RankTruncation.Implements A c.eval (fun i => n.eval i*3) ask finish := by
    refine RankTruncation.assemble (r := c.eval) (k := fun i => n.eval i * 3)
      ⟨c,rfl⟩ ⟨n*C 3,by funext i; simp⟩ ask finish ?_ ?_
    · intro X s w t i hw ht hi
      exact hi.unary.append (hw.pair ht)
    · intro X s w t r hw _ hr
      exact found_clock (hw.length.eval n) r hr true
  obtain ⟨A,_,run⟩ := built
  have each (w : List Bool) :
      ∃ e : Transcript (A.coins.eval w.length) ≃ Transcript (c.eval w.length),
        ∀ t, (A.batch w t).length = n.eval w.length * 3 ∧
          A.output (characteristic O) w t = canonical w (e t) := by
    obtain ⟨e,he⟩ := run w
    refine ⟨e,fun t => ⟨(congrArg List.length (he t).1).trans List.length_ofFn,?_⟩⟩
    obtain ⟨y,bad,cert,room,wrong,gap⟩ := margin w (e t)
    have sep := grid_separates (D w (e t)) (pos _) (size _) (grid w (e t)) y cert room bad wrong gap
    rw [(he t).2]
    simp only [finish,ask,spec]
    apply Bool.eq_iff_iff.mpr
    rw [Instance.found_iff]
    exact ⟨fun h => (D w (e t)).agrees sep h,fun h => h ▸ sep⟩
  refine ⟨O,np,A,each,fun w => ?_⟩
  obtain ⟨e,h⟩ := each w
  simp only [fun t => (h t).2]
  let fail := fun t => canonical w t ≠ characteristic L w
  have rate := err w
  rw [Fintype.card_congr e,eventCount_card,Nat.card_congr (e.subtypeEquivOfSubtype (p := fail))]
  rw [eventCount_card] at rate
  exact rate

end NPOracle.ScoreBatch
