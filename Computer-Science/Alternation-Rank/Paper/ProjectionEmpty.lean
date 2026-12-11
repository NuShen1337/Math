import Complexitylib.Classes.Randomized.ApproximateCounting.Relative.Defs
import Complexitylib.Classes.Randomized.ApproximateCounting.Power

namespace NPOracle.ProjectionBucket

open Complexity Complexity.ApproximateCounting Complexity.ApproximateCounting.Relative

private theorem weak_zero {n e : Nat} (S : Finset (BitString n))
    (s : BitString (Weak.hashingSeedWidth n e)) :
    Weak.hashingEstimate S s = 0 ↔ S = ∅ := by
  simp [Weak.hashingEstimate,Weak.estimate,Weak.hashingResponses,Weak.zeroLevel]

/-- The zero-width probe is exact on every seed, independently of the error budget. -/
theorem estimate_zero {n p f : Nat} (S : Finset (BitString n))
    (s : BitString (seedWidth n p f)) (hp : 0 < p) :
    hashingEstimate p f S s = 0 ↔ S = ∅ := by
  have h : relativeCopies p ≠ 0 := by unfold relativeCopies; positivity
  unfold hashingEstimate boostedEstimate upperRootEstimate
  rw [← Nat.lt_one_iff,Nat.nthRoot_lt_iff h,one_pow,Nat.lt_one_iff]
  change BitString (Weak.hashingSeedWidth (relativeCopies p * n) (errorBits n p f)) at s
  rw [Nat.mul_eq_zero,weak_zero (e := errorBits n p f) (cartesianPower S (relativeCopies p)) s]
  simp [← Finset.card_eq_zero,card_cartesianPower,h]

end NPOracle.ProjectionBucket
