import Paper.ScoreBatch
import Paper.ScoreGridClock

namespace NPOracle.ScoreBatch

open BitEmit BitOracleTime RawSATBatch AdaptiveSATBlocks

open TodaExistential.Timed Polynomial ProjectionBucket ScoreGrid

variable {c n l : Polynomial Nat} (D : Family c n l) (k bits : Polynomial Nat)

theorem grid_clock
    (pos : ∀ i, 0 < k.eval i)
    (grid : ∀ w t i, (D w t).cut i = threshold (k.eval w.length) i.val)
    (fit : ∀ w t y, (D w t).score y < 2^bits.eval w.length)
    (machine : ∀ {X : Type} {s : X → List Bool} (w : X → List Bool)
      (t : ∀ x, Transcript (c.eval (w x).length)) (y : ∀ x, Transcript (l.eval (w x).length)),
      Writes s w → Writes s (fun x => List.ofFn (t x)) → Writes s (fun x => List.ofFn (y x)) →
      Checks s (fun x => (D (w x) (t x)).certified (y x)) ∧
      Writes s (fun x => lowBits (bits.eval (w x).length) ((D (w x) (t x)).score (y x))) ∧
      Tests s (fun x => (D (w x) (t x)).out (y x))) : Clocked D := by
  intro X s w t i y hw ht hi hy
  obtain ⟨cert,score,out⟩ := machine w t y hw ht hy
  have pass := threshold_check (hw.length.eval bits) (hw.length.eval k) hi
    (fun _ => pos _) score (fun x => fit (w x) (t x) (y x))
  exact ⟨cert.and (pass.congr (fun x => by rw [grid])),out⟩

/-- The count `bad` denotes one plus the largest wrong score.
The bound on all wrong scores also allows an empty wrong side. -/
theorem grid_separates {r z : Nat} (I : Instance r z) {b : Bool} {d m : Nat}
    (pos : 0 < d) (size : 2*d*m ≤ r) (grid : ∀ i, I.cut i = threshold d i.val)
    (y : Transcript z) (cert : I.certified y)
    (fit : I.score y + 1 < 2^m) (bad : Nat)
    (wrong : ∀ x, I.certified x → I.out x ≠ b → I.score x < bad)
    (gap : d*bad + (I.score y+1) ≤ d*(I.score y+1)) : I.separates b := by
  obtain ⟨j,lo,hi⟩ := separator pos fit gap
  let i := j.castLE size
  have eq : I.cut i = threshold d j.val := grid i
  refine ⟨i,⟨y,cert,eq.trans_le hi⟩,fun x hx => ?_⟩
  by_contra e
  exact (wrong x hx.1 e).not_ge (lo.trans (eq.symm.trans_le hx.2))

end NPOracle.ScoreBatch
