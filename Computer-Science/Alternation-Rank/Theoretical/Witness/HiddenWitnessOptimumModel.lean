import Theoretical.Witness.QuantumLayerModel
import Theoretical.Quantum.OrderedGramSDPModel

open scoped BigOperators

namespace NPOracle.OrderedWitness

/-- Fixed-schedule hidden-witness circuits, allowing one directly queried
membership bit at each designated direct stage. The width schedule counts
only the nondirect stages. -/
def HiddenAchieves (a marks : Nat) (width : Nat → Nat) (r tests directBudget : Nat) (p : ℝ) : Prop :=
  ∃ (B : Type) (finite : Fintype B),
    letI := finite
    ∃ (schedule : WitnessSchedule B a marks) (direct : Nat → Bool) (out : B → Bool)
      (gates : Nat → (EuclideanSpace ℂ B →ₗᵢ[ℂ] EuclideanSpace ℂ B)),
      (∀ t x, gates t x = schedule.post t x) ∧
      (∀ t < r, schedule.paidWidth direct t = width t) ∧
      (∀ t < r, direct t = true → (schedule.batch t).width ≤ 1 ∧
        (schedule.batch t).budget ≤ 1 ∧
        ∀ u, ∃ addr, (schedule.batch t).question u = WitnessQuestion.member addr) ∧
      (∀ t < r, direct t = false → (schedule.batch t).budget ≤ tests) ∧
      ((Finset.range r).filter fun t => direct t = true).card ≤ directBudget ∧
      ∀ (i : Fin (a + 1)) (z : Witnesses a marks), p ≤ schedule.orderedSuccess r out i z

/-- The replacement loss in the manuscript, with generic mark alphabet size
in place of the special alphabet of size two to the witness bit length. -/
noncomputable def hiddenReplacementLoss (marks : Nat) (width : Nat → Nat) (r tests directBudget : Nat) : ℝ :=
  (∑ t ∈ Finset.range r, 2 * Real.sqrt ((width t : ℝ) * tests / marks)) +
    2 * directBudget * Real.sqrt (1 / (marks : ℝ))

noncomputable def hiddenOptimum (a marks : Nat) (width : Nat → Nat) (r tests directBudget : Nat) : ℝ :=
  sSup {p | HiddenAchieves a marks width r tests directBudget p}

end NPOracle.OrderedWitness
