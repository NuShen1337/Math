import Paper.ProjectionQueries
import Paper.ProjectionAnswers
import Paper.ProjectionWeakCompare

namespace NPOracle.ProjectionBucket

open BitEmit Complexity Complexity.ApproximateCounting Complexity.PairwiseIndependentHash
open Complexity.ApproximateCounting.Relative RawSATBatch TodaExistential.Timed BitOracleTime

private theorem unravel {a b : Nat} (t : Transcript (a*b)) (P : Fin a × Fin b → Prop)
    (h : ∀ i, t i = true ↔ P (finProdFinEquiv.symm i)) :
    ∀ j i, t (finProdFinEquiv (j,i)) = true ↔ P (j,i) := by
  intro j i
  rw [h,Equiv.symm_apply_apply]

theorem estimate_row {d e : Nat} (S : Finset (Transcript d))
    (s : Transcript (Weak.hashingSeedWidth d e))
    (ans : Transcript ((d+4)*(12*e+1)))
    (ha : ∀ i, ans i = true ↔ (S.filter fun x =>
        affineEval (trialSeed s i) x = fun _ => false).Nonempty) :
    Weak.estimate (votes ans) = Weak.hashingEstimate (errorBits := e) S s := by
  refine estimate_votes (e := e) S s ans ?_
  exact unravel ans (fun z : Fin (d+4) × Fin (12*e+1) =>
    (S.filter fun x => affineEval (blocksEquiv (12*e+1)
        (affineSeedWidth d z.1.val) (Weak.levelSeed s z.1) z.2) x = fun _ => false).Nonempty) ha

theorem polynomial_probes (n p : Polynomial Nat) :
    ∃ q : Polynomial Nat, (fun m => (poweredWidth (n.eval m) (p.eval m)+4) *
      (12*errorBits (n.eval m) (p.eval m) 5+1)) = q.eval := by
  let d := Polynomial.C 8 * p * n
  refine ⟨(d + Polynomial.C 4) * (Polynomial.C 12 * (d + Polynomial.C 2 + Polynomial.C 5) + 1),?_⟩
  funext i
  simp [poweredWidth,relativeCopies,errorBits,d]

end NPOracle.ProjectionBucket
