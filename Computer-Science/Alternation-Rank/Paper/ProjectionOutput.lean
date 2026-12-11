import Paper.ProjectionOutputModel
import Paper.ProjectionBudget
import Theoretical.Machines.Core.WordBatch
import Paper.ProjectionReadout
import Paper.ProjectionNumber
import Paper.ProjectionEmpty
import Theoretical.Hierarchy.Advice.RandomQueryError
import Theoretical.Hierarchy.Advice.AdviceTests

namespace NPOracle.ProjectionBucket

open BitEmit Complexity Complexity.ApproximateCounting Complexity.PairwiseIndependentHash
open Complexity.ApproximateCounting.Relative RawSATBatch TodaExistential.Timed BitOracleTime

open BinaryResidue

theorem count_projection (n p l f : Polynomial Nat) (pos : ∀ i, 0 < p.eval i)
    (R : (w : List Bool) → Transcript (n.eval w.length) → Transcript (l.eval w.length) → Prop)
    (check : ∀ {X : Type} {t : X → List Bool} (w : X → List Bool)
      (x : ∀ i, Transcript (n.eval (w i).length)) (y : ∀ i, Transcript (l.eval (w i).length)),
      Writes t w → Writes t (fun i => List.ofFn (x i)) →
      Writes t (fun i => List.ofFn (y i)) → Checks t (fun i => R (w i) (x i) (y i))) :
    Counter n p f (fun w => projected (R w)) := by
  let length := (Writes.input (id : List Bool → List Bool)).length
  have hn := length.eval n
  have hp := length.eval p
  have hf := length.eval f
  obtain ⟨O,np,hO⟩ := queries_np n p l f.eval hf (fun w _ => R w)
    (fun w _ x y hw _ hx hy => check w x y hw hx hy)
  let d := fun i => seedWidth (n.eval i) (p.eval i) (f.eval i)
  let k := fun i => probes (n.eval i) (p.eval i) (f.eval i)
  have hd : Counts (id : List Bool → List Bool) (fun w => d w.length) := seed_clock hn hp hf
  let c := randomBudget n p f
  have hc := budget_bound n p f
  let tape := fun (w : List Bool) (s : Transcript (c.eval w.length)) =>
    padCoinPrefix (hc w.length) s
  let ask := fun (w : List Bool) (s : Transcript (c.eval w.length)) (i : Fin (k w.length)) =>
    ThresholdEncoding.unary i.val ++ false :: beforeInput w (tape w s)
  let finish := fun (w : List Bool) (_ : Transcript (c.eval w.length)) (a : Transcript (k w.length)) =>
    lowBits (n.eval w.length+1) (boostedEstimate (p.eval w.length) (Weak.estimate
      (votes (n := poweredWidth (n.eval w.length) (p.eval w.length))
        (e := errorBits (n.eval w.length) (p.eval w.length) (f.eval w.length)) a)))
  let value := fun (w : List Bool) (s : Transcript (c.eval w.length)) =>
    hashingEstimate (p.eval w.length) (f.eval w.length) (projected (R w)) (tape w s)
  refine ⟨O,np,c,ask,finish,value,?_,?_,?_,?_⟩
  · intro i
    simp only [c,randomBudget,Polynomial.eval_mul,Polynomial.eval_add,
      Polynomial.eval_C,Polynomial.eval_one]
    rfl
  · refine compile_words c (k := k) (probes_clock hn hp hf) ask finish ?_ ?_
    · intro X t w s i hw hs hi
      have pre := prefix_writer (hd.pull w hw) (fun x => hc (w x).length) s hs
      exact hi.unary.append ((Writes.fixed t [false]).append (hw.pair pre))
    · intro X t w s a hw _ ha
      exact number_writer (hw.length.eval n) (hw.length.eval p) (hw.length.eval f)
        (fun _ => pos _) a ha
  · intro w s
    refine ⟨hashingEstimate_lt_two_pow_succ _ _ (pos _),estimate_zero _ _ (pos _),?_⟩
    let a := fun i => characteristic O (ask w s i)
    have eq := estimate_row (d := poweredWidth (n.eval w.length) (p.eval w.length))
      (e := errorBits (n.eval w.length) (p.eval w.length) (f.eval w.length))
      (power (projected (R w)) (relativeCopies (p.eval w.length))) (tape w s) a
      (fun i => (@decide_eq_true_iff _ (Classical.propDecidable _)).trans (hO w false _ i))
    exact congrArg (fun v => lowBits (n.eval w.length+1) (boostedEstimate (p.eval w.length) v)) eq
  · intro w
    exact RandomQuery.prefix_bound (hc w.length)
      (fun s => ¬ IsRelativeApproximation (p.eval w.length) (projected (R w)).card
        (hashingEstimate (p.eval w.length) (f.eval w.length) (projected (R w)) s))
      _ (projected_error (R w) _ _ (pos _))

end NPOracle.ProjectionBucket
