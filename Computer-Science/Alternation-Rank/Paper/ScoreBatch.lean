import Paper.ScoreBatchCorrect
import Paper.ScoreBatchClock
import Theoretical.Hierarchy.Advice.GapBatch

namespace NPOracle.ScoreBatch

open BitEmit BitOracleTime RawSATBatch AdaptiveSATBlocks

open TodaExistential.Timed Polynomial

private theorem run_batch {O L : List Bool → Prop} (np : InNP O) (c k : Polynomial Nat) {slots : Nat → Nat}
    (hs : ∃ p : Polynomial Nat, slots = p.eval)
    (ask : (w : List Bool) → Transcript (c.eval w.length) → Fin (slots w.length) → List Bool)
    (finish : (w : List Bool) → Transcript (c.eval w.length) → Transcript (slots w.length) → Option Bool)
    (before : ∀ {X : Type} {s : X → List Bool} (w : X → List Bool)
      (t : ∀ x, Transcript (c.eval (w x).length)) (i : ∀ x, Fin (slots (w x).length)),
      Writes s w → Writes s (fun x => List.ofFn (t x)) → Counts s (fun x => (i x).val) →
      Writes s (fun x => ask (w x) (t x) (i x)))
    (after : ∀ {X : Type} {s : X → List Bool} (w : X → List Bool)
      (t : ∀ x, Transcript (c.eval (w x).length)) (ans : ∀ x, Transcript (slots (w x).length))
      (b : Bool), Writes s w → Writes s (fun x => List.ofFn (t x)) →
      Writes s (fun x => List.ofFn (ans x)) →
      Checks s (fun x => finish (w x) (t x) (ans x) = some b))
    (pos : ∀ n, 0 < k.eval n)
    (gap : ∀ w : List Bool,
      let out := fun t => finish w t (fun i => characteristic O (ask w t i))
      Fintype.card (Transcript (c.eval w.length)) +
        k.eval w.length * eventCount _ (fun t => out t = some (!(characteristic L w))) ≤
        k.eval w.length * eventCount _ (fun t => out t = some (characteristic L w))) :
    InBPPNPBatch L := by
  obtain ⟨p,rfl⟩ := hs
  exact GapMajority.batch np c k p ask finish before after pos gap

variable {c n l : Polynomial Nat} (D : Family c n l) (L : List Bool → Prop)
  (k : Polynomial Nat)

theorem separated_batch (h : Clocked D) (pos : ∀ i, 0 < k.eval i)
    (gap : ∀ w : List Bool,
      let b := characteristic L w
      Fintype.card (Transcript (c.eval w.length)) +
        k.eval w.length * eventCount _ (fun t => (D w t).separates (!b)) ≤
        k.eval w.length * eventCount _ (fun t => (D w t).separates b)) :
    InBPPNPBatch L := by
  obtain ⟨O,np,spec⟩ := oracle D h
  refine run_batch (slots := fun i => n.eval i * 3) np c k
    ⟨n * C 3,by funext i; simp⟩
    (fun w t i => ThresholdEncoding.unary i.val ++ beforeInput w t)
    (fun _ _ a => decode a) ?_ ?_ pos ?_
  · intro X s w t i hw ht hi
    exact hi.unary.append (hw.pair ht)
  · intro X s w t ans b hw _ ha
    exact decode_clock (hw.length.eval n) ans ha b
  · intro w out
    have correct (t : Transcript (c.eval w.length)) (b : Bool) :
        out t = some b ↔ (D w t).separates b := by
      dsimp only [out]
      simp only [spec,Instance.decoded]
    simpa only [correct] using gap w

/-- Errors on the canonical run bound all wrong non-abstaining votes.
A correct separator contributes a vote even when its score is not known. -/
theorem canonical_batch (h : Clocked D) (pos : ∀ i, 0 < k.eval i)
    (canonical : (w : List Bool) → Transcript (c.eval w.length) → Bool)
    (best : ∀ w t, (D w t).maximum (canonical w t))
    (gap : ∀ w : List Bool,
      let b := characteristic L w
      Fintype.card (Transcript (c.eval w.length)) +
        k.eval w.length * eventCount _ (fun t => canonical w t ≠ b) ≤
        k.eval w.length * eventCount _ (fun t => canonical w t = b ∧ (D w t).separates b)) :
    InBPPNPBatch L := by
  apply separated_batch D L k h pos
  intro w b
  refine le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (eventCount_mono ?_)) _)
    ((gap w).trans (Nat.mul_le_mul_left _ (eventCount_mono (fun _ ht => ht.2))))
  intro t ht
  have eq := (D w t).sound (best w t) (((D w t).decoded (!b)).mpr ht)
  exact eq.trans_ne (show (!b) ≠ b by cases b <;> decide)

end NPOracle.ScoreBatch
