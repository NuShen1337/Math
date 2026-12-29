import Statement.Bounds.Spectra.CostData
import Mathlib.Data.ENat.Lattice

/-! # Order and denominator budgets for a fixed window and target -/

noncomputable section
namespace BoundaryDomains.Bounds.Experiment

variable {X : Type*} (A : Experiment X) (q : X → ℕ) (z t : ℝ)

/-- The same witness must pass both positive integer caps. -/
def meets (d b : ℕ) : Prop :=
  0 < d ∧ 0 < b ∧ ∃ x, A.cost x ≤ d ∧ q x ≤ b ∧ A.error x ≤ z ∧ t ≤ A.score x

/-- Least denominator under an order cap, with infinity for an empty fiber. -/
def denominator (d : ℕ) : ℕ∞ := ⨅ b : ℕ, ⨅ _ : A.meets q z t d b, (b : ℕ∞)

/-- Least order under a denominator cap, with infinity for an empty fiber. -/
def orderAt (b : ℕ) : ℕ∞ := ⨅ d : ℕ, ⨅ _ : A.meets q z t d b, (d : ℕ∞)

/-- No feasible pair improves at least one cap without raising the other. -/
def efficient (d b : ℕ) : Prop :=
  A.meets q z t d b ∧
    ∀ i j, i ≤ d → j ≤ b → A.meets q z t i j → d ≤ i ∧ b ≤ j

end BoundaryDomains.Bounds.Experiment
