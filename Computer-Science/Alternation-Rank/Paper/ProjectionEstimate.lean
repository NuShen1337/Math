import Paper.ProjectionBucket
import Theoretical.Witness.ProbabilityModel
import Complexitylib.Classes.Randomized.ApproximateCounting.Relative

namespace NPOracle.ProjectionBucket

open Complexity Complexity.ApproximateCounting Complexity.ApproximateCounting.Relative

variable {n : Nat} {W : Type}

theorem power_eq (R : Transcript n → W → Prop) (k : Nat) :
    cartesianPower (projected R) k = power (projected R) k := rfl

theorem projected_error (R : Transcript n → W → Prop) (p f : Nat) (hp : 0 < p) :
    2^f * eventCount (Transcript (seedWidth n p f)) (fun s =>
      ¬ IsRelativeApproximation p (projected R).card (hashingEstimate p f (projected R) s)) ≤
      Fintype.card (Transcript (seedWidth n p f)) := by
  classical
  have h := eventProb_failureEvent_le_two_pow (failureBits := f) (projected R) hp
  unfold eventProb at h
  have bound := (div_le_div_iff₀ (by positivity) (by positivity)).mp h
  rw [one_mul,mul_comm] at bound
  have eq : eventCount (Transcript (seedWidth n p f)) (fun s =>
      ¬ IsRelativeApproximation p (projected R).card (hashingEstimate p f (projected R) s)) =
      (failureEvent p f (projected R)).card := by
    unfold eventCount
    congr 1
    ext
    simp [failureEvent,successEvent]
  rw [eq]
  simp only [Transcript,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  exact_mod_cast bound

end NPOracle.ProjectionBucket
