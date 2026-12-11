import Paper.ProjectionVote
import Complexitylib.Classes.Randomized.Hashing

namespace NPOracle.ProjectionBucket

open AdaptiveSATBlocks Complexity Complexity.ApproximateCounting
open Complexity.PairwiseIndependentHash

/-- Each side can use the same table layout, including the width-zero level,
where the only possible target is the empty string. -/
theorem estimate_votes {n e : Nat} (S : Finset (Transcript n))
    (s : Transcript (Weak.hashingSeedWidth n e))
    (ans : Transcript ((n+4)*(12*e+1)))
    (ha : ∀ (j : Weak.Level n) (i : Fin (12*e+1)),
      ans (finProdFinEquiv (j,i)) = true ↔ (S.filter fun x =>
        affineEval (blocksEquiv (12*e+1) (affineSeedWidth n j.val)
          (Weak.levelSeed s j) i) x = fun _ => false).Nonempty) :
    Weak.estimate (votes ans) = Weak.hashingEstimate (errorBits := e) S s := by
  unfold Weak.hashingEstimate
  apply congrArg Weak.estimate
  funext j
  unfold votes Weak.hashingResponses
  split
  · rename_i hj
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, readTable, ha]
    constructor
    · exact fun ⟨x,hx⟩ => ⟨x,(Finset.mem_filter.mp hx).1⟩
    · rintro ⟨x,hx⟩
      refine ⟨x,Finset.mem_filter.mpr ⟨hx,?_⟩⟩
      funext i
      exact False.elim (by have := i.isLt; omega)
  · have hc : popCount (readTable ans j) =
        blockEventCount (k := 12*e+1)
          ((affine n j.val).nonemptyCellEvent S (fun _ => false)) (Weak.levelSeed s j) := by
      unfold popCount blockEventCount
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro i _
      rw [mem_nonemptyCellEvent_iff]
      exact ha j i
    unfold majority
    rw [hc]
    rfl

/-- Both sides use the same master seed and their own answer table. -/
theorem compare_votes {n e : Nat} (S : Bool → Finset (Transcript n))
    (s : Transcript (Weak.hashingSeedWidth n e))
    (ans : Bool → Transcript ((n+4)*(12*e+1)))
    (ha : ∀ b (j : Weak.Level n) (i : Fin (12*e+1)),
      ans b (finProdFinEquiv (j,i)) = true ↔ ((S b).filter fun x =>
        affineEval (blocksEquiv (12*e+1) (affineSeedWidth n j.val)
          (Weak.levelSeed s j) i) x = fun _ => false).Nonempty) :
    decide (Weak.estimate (votes (ans false)) < Weak.estimate (votes (ans true))) =
      decide (Weak.hashingEstimate (errorBits := e) (S false) s <
        Weak.hashingEstimate (errorBits := e) (S true) s) := by
  rw [estimate_votes _ _ _ (ha false), estimate_votes _ _ _ (ha true)]

end NPOracle.ProjectionBucket

