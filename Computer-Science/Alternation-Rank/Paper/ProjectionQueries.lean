import Paper.ProjectionNP
import Paper.ProjectionSeedRead

namespace NPOracle.ProjectionBucket

open BitEmit Complexity Complexity.ApproximateCounting Complexity.PairwiseIndependentHash
open Complexity.ApproximateCounting.Relative RawSATBatch TodaExistential.Timed

def trialSeed {d e : Nat} (seed : Transcript (Weak.hashingSeedWidth d e))
    (idx : Fin ((d+4)*(12*e+1))) :=
  let ji := finProdFinEquiv.symm idx
  blocksEquiv (12*e+1) (affineSeedWidth d ji.1.val) (Weak.levelSeed seed ji.1) ji.2

/-- The unary prefix determines both the hash width and the repetition.
Both choices of the relation bit use the same language and seed layout. -/
theorem queries_np (n p l : Polynomial Nat) (f : Nat → Nat)
    (hf : Counts (id : List Bool → List Bool) (fun w => f w.length))
    (R : (w : List Bool) → Bool → Transcript (n.eval w.length) → Transcript (l.eval w.length) → Prop)
    (check : ∀ {X : Type} {t : X → List Bool} (w : X → List Bool) (b : X → Bool)
      (x : ∀ i, Transcript (n.eval (w i).length)) (y : ∀ i, Transcript (l.eval (w i).length)),
      Writes t w → Tests t b → Writes t (fun i => List.ofFn (x i)) →
      Writes t (fun i => List.ofFn (y i)) → Checks t (fun i => R (w i) (b i) (x i) (y i))) :
    ∃ O, InNP O ∧ ∀ (w : List Bool) (b : Bool)
      (seed : Transcript (seedWidth (n.eval w.length) (p.eval w.length) (f w.length)))
      (idx : Fin ((poweredWidth (n.eval w.length) (p.eval w.length) + 4) *
        (12 * errorBits (n.eval w.length) (p.eval w.length) (f w.length) + 1))),
      O (ThresholdEncoding.unary idx.val ++ b :: beforeInput w seed) ↔
      ((power (projected (R w b)) (relativeCopies (p.eval w.length))).filter
        fun x => affineEval (trialSeed seed idx) x = fun _ => false).Nonempty := by
  let A := Σ w : List Bool, Bool × Transcript (seedWidth (n.eval w.length) (p.eval w.length) (f w.length))
  let src := fun a : A => a.2.1 :: beforeInput a.1 a.2.2
  let d := fun a : A => poweredWidth (n.eval a.1.length) (p.eval a.1.length)
  let e := fun a : A => errorBits (n.eval a.1.length) (p.eval a.1.length) (f a.1.length)
  let k := fun a => (d a + 4) * (12 * e a + 1)
  let s := rowInput src k
  have input := (Writes.input src).row k
  have hb : Tests s (fun z => z.1.2.1) := input.head
  obtain ⟨hw,hs⟩ := read_frame (s := s) (w := fun z => z.1.1)
    (r := fun z => List.ofFn z.1.2.2) (input.drop (Counts.constant _ 1))
  have hn := hw.length.eval n
  have hp := hw.length.eval p
  have he := error_clock hn hp (hf.pull (fun z : Rows k => z.1.1) hw)
  have repeats := repeats_clock he
  have col := Counts.column src k
  have left := Counts.prodLeft (m := fun z : Rows k => d z.1 + 4) (i := fun z => z.2) col repeats
  have right := Counts.prodRight (m := fun z : Rows k => d z.1 + 4) (i := fun z => z.2) col repeats
  have trial := trial_writer (powered_clock hn hp) he (fun z => z.1.2.2) hs
    (fun z => (finProdFinEquiv.symm z.2).1) left (fun z => (finProdFinEquiv.symm z.2).2) right
  obtain ⟨O,np,spec⟩ := bucket_np hn (hw.length.eval l) (copies_clock hp) left
    (fun z => R z.1.1 z.1.2.1) (fun z => trialSeed z.1.2.2 z.2) trial
    (fun u x y h hx hy => check (fun i => (u i).1.1) (fun i => (u i).1.2.1)
      x y (hw.pull u h) (Writes.pull hb u h) hx hy)
  exact ⟨O,np,fun w b seed idx => spec ⟨⟨w,b,seed⟩,idx⟩⟩

end NPOracle.ProjectionBucket
