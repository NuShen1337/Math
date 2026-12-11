import Theoretical.Witness.WitnessBatchesModel
import Mathlib.Algebra.Order.Archimedean.Real.Basic

open scoped BigOperators

namespace NPOracle.WitnessBatchPlan

/-- A finite classical randomized protocol for ordered hidden witnesses,
with a bound on the actual branch tests plus direct membership tests. -/
def ClassicalHiddenAchieves (a marks r m budget : Nat) (p : ℝ) : Prop :=
  ∃ (Tape : Type) (finite : Fintype Tape),
    letI := finite
    ∃ (prior : Tape → ℝ) (plans : Tape → WitnessBatchPlan a marks r m),
      (∀ tape, 0 ≤ prior tape) ∧ (∑ tape, prior tape) = 1 ∧
      (∀ (i : Fin (a + 1)) tape (z : Witnesses a marks),
        (((plans tape).tree.trace (fun q => q.answer (OrderedWitness.active i) z)).map
          WitnessQuestion.cost).sum ≤ budget) ∧
      ∀ i : Fin (a + 1), p ≤ ∑ tape, prior tape * ∑ z, uniformPrior _ z *
        correctness OrderedWitness.active (plans tape) z i

noncomputable def classicalHiddenOptimum (a marks r m budget : Nat) : ℝ :=
  sSup {p | ClassicalHiddenAchieves a marks r m budget p}

end NPOracle.WitnessBatchPlan
