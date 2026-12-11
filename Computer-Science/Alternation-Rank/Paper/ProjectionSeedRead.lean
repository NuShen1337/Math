import Paper.ProjectionSizes
import Theoretical.Machines.BitOracle.BitBlockRows

namespace NPOracle.ProjectionBucket

open BitEmit Complexity Complexity.ApproximateCounting Complexity.PairwiseIndependentHash

variable {X : Type} {s : X → List Bool} {n e : X → Nat}

/-- Read a variable-width block at its actual position in the flat seed. -/
theorem level_writer (hn : Counts s n) (he : Counts s e)
    (seed : ∀ x, Transcript (Weak.hashingSeedWidth (n x) (e x)))
    (hs : Writes s (fun x => List.ofFn (seed x)))
    (j : ∀ x, Weak.Level (n x)) (hj : Counts s (fun x => (j x).val)) :
    Writes s (fun x => List.ofFn (Weak.levelSeed (seed x) (j x))) := by
  let k := fun x => (j x).val
  let width := fun x => Weak.levelSeedWidth (n x) (e x) (j x)
  have offset := hj.sum
    (fun x i => Weak.levelSeedWidth (n x) (e x) (Fin.castLE (j x).isLt.le i))
    (level_clock (hn.row k) (he.row k)
      (fun z => Fin.castLE (j z.1).isLt.le z.2) (Counts.column s k))
  apply Writes.digits (level_clock hn he j hj)
  refine Tests.digit (f := fun z : Rows width => seed z.1) (hs.row width)
    (fun z => finSigmaFinEquiv (n := Weak.levelSeedWidth (n z.1) (e z.1)) ⟨j z.1,z.2⟩) ?_
  exact ((offset.row width).add (Counts.column s width)).same fun z =>
    (finSigmaFinEquiv_apply (n := Weak.levelSeedWidth (n z.1) (e z.1)) ⟨j z.1,z.2⟩).symm

/-- The repetition index selects one affine seed within the chosen level. -/
theorem trial_writer (hn : Counts s n) (he : Counts s e)
    (seed : ∀ x, Transcript (Weak.hashingSeedWidth (n x) (e x)))
    (hs : Writes s (fun x => List.ofFn (seed x)))
    (j : ∀ x, Weak.Level (n x)) (hj : Counts s (fun x => (j x).val))
    (i : ∀ x, Fin (12 * e x + 1)) (hi : Counts s (fun x => (i x).val)) :
    Writes s (fun x => List.ofFn (blocksEquiv (12 * e x + 1)
      (affineSeedWidth (n x) (j x).val) (Weak.levelSeed (seed x) (j x)) (i x))) :=
  Writes.subrow (m := fun x => 12 * e x + 1)
    (bits := fun x => Weak.levelSeed (seed x) (j x)) (affine_clock hn hj)
    (level_writer hn he seed hs j hj) i hi

end NPOracle.ProjectionBucket
