import Paper.ProjectionReadout
import Paper.ProjectionBatch

namespace NPOracle.ProjectionBucket

open BitEmit Complexity Complexity.ApproximateCounting Complexity.PairwiseIndependentHash
open Complexity.ApproximateCounting.Relative RawSATBatch TodaExistential.Timed BitOracleTime

/-- An inverse-polynomial gap relative to the union suffices even
when the two projections overlap and most inputs have no certificate. -/
theorem exclusive_batch (n p l : Polynomial Nat)
    (R : (w : List Bool) → Bool → Transcript (n.eval w.length) → Transcript (l.eval w.length) → Prop)
    (check : ∀ {X : Type} {t : X → List Bool} (w : X → List Bool) (b : X → Bool)
      (x : ∀ i, Transcript (n.eval (w i).length)) (y : ∀ i, Transcript (l.eval (w i).length)),
      Writes t w → Tests t b → Writes t (fun i => List.ofFn (x i)) →
      Writes t (fun i => List.ofFn (y i)) → Checks t (fun i => R (w i) (b i) (x i) (y i)))
    (L : List Bool → Prop) (cut : Nat)
    (gap : ∀ w : List Bool, cut ≤ w.length →
      let b := characteristic L w
      let a := projected (R w b)
      let z := projected (R w (!b))
      0 < p.eval w.length ∧ (a ∪ z).Nonempty ∧
        p.eval w.length * z.card + 4 * (a ∪ z).card ≤ p.eval w.length * a.card) :
    InBPPNPBatch L := by
  obtain ⟨O,np,hO⟩ := queries_np n p l (fun _ => 5) (Counts.constant _ 5) R check
  let d := fun i => poweredWidth (n.eval i) (p.eval i)
  let e := fun i => errorBits (n.eval i) (p.eval i) 5
  let r := fun i => seedWidth (n.eval i) (p.eval i) 5
  let k := fun i => (d i+4)*(12*e i+1)
  let finish := fun i (a b : Transcript (k i)) =>
    decide (Weak.estimate (votes (n := d i) (e := e i) a) < Weak.estimate (votes b))
  have length := (Writes.input (id : List Bool → List Bool)).length
  refine two_batches (d := r) (k := k) np (polynomial_probes n p)
    (seed_clock (length.eval n) (length.eval p) (Counts.constant _ 5)) finish ?_ cut ?_
  · intro X t w a b hw ha hb
    have hn := hw.length.eval n
    have hp := hw.length.eval p
    exact vote_compare (powered_clock hn hp) (error_clock hn hp (Counts.constant t 5)) a b ha hb
  intro w hw row
  obtain ⟨pos,hu,hg⟩ := gap w hw
  have rate := weak_decision_error (R w) (characteristic L w) (p.eval w.length) pos hu hg
  have eq (s : Transcript (r w.length)) (b : Bool) :
      Weak.estimate (votes (row s b)) =
        weakEstimate (p.eval w.length) 5 (projected (R w b)) s := by
    refine estimate_row (d := d w.length) (e := e w.length)
      (power (projected (R w b)) (relativeCopies (p.eval w.length))) s (row s b) ?_
    intro i
    exact (@decide_eq_true_iff _ (Classical.propDecidable _)).trans (hO w b s i)
  have same : (fun s => finish w.length (row s false) (row s true) ≠ characteristic L w) =
      (fun s => decide (weakEstimate (p.eval w.length) 5 (projected (R w false)) s <
        weakEstimate (p.eval w.length) 5 (projected (R w true)) s) ≠ characteristic L w) := by
    funext s
    unfold finish
    rw [eq,eq]
  rw [same]
  exact (Nat.mul_le_mul_right _ (show 3 ≤ 10 by decide)).trans rate

end NPOracle.ProjectionBucket
