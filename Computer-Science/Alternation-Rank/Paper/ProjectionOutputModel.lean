import Theoretical.Machines.Core.WordBatchModel
import Paper.ProjectionBucketModel
import Theoretical.Hierarchy.Toda.TodaBatchModel
import Complexitylib.Classes.Randomized.ApproximateCounting.Relative.Defs

namespace NPOracle.ProjectionBucket

open BitOracleTime TodaExistential.Timed RawSATBatch Complexity.ApproximateCounting
  Complexity.ApproximateCounting.Relative

def probes (n p f : Nat) := (poweredWidth n p+4)*(12*errorBits n p f+1)

def Counter (n p f : Polynomial Nat) (S : (w : List Bool) → Finset (Transcript (n.eval w.length))) :=
  let k := fun i => probes (n.eval i) (p.eval i) (f.eval i)
  ∃ O, InNP O ∧ ∃ (c : Polynomial Nat)
    (ask : (w : List Bool) → Transcript (c.eval w.length) → Fin (k w.length) → List Bool)
    (finish : (w : List Bool) → Transcript (c.eval w.length) → Transcript (k w.length) → List Bool)
    (value : (w : List Bool) → Transcript (c.eval w.length) → Nat),
    (∀ i, let d := 8*p.eval i*n.eval i
          c.eval i = k i * ((d+3)*(d+1))) ∧
    WordBatch c k ask finish ∧
    (∀ w t, value w t < 2^(n.eval w.length+1) ∧ (value w t = 0 ↔ S w = ∅) ∧
      finish w t (fun i => characteristic O (ask w t i)) =
        List.ofFn (fun i : Fin (n.eval w.length+1) => (value w t).testBit i.val)) ∧
    ∀ w : List Bool, 2^(f.eval w.length) * eventCount (Transcript (c.eval w.length))
      (fun t => ¬IsRelativeApproximation (p.eval w.length) (S w).card (value w t)) ≤
      Fintype.card (Transcript (c.eval w.length))

end NPOracle.ProjectionBucket
