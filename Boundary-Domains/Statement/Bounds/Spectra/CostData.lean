import Statement.Foundations.Experiments.Model

/-! # Scores with a resource bound, also for empty feasible sets -/

noncomputable section
namespace BoundaryDomains.Bounds

/-- A class of witnesses with three numerical measurements. The order arguments
also work with signed costs. For dimension budgets use a nonnegative cost. -/
structure Experiment (X : Type*) where
  cost : X → ℝ
  error : X → ℝ
  score : X → ℝ

variable {X : Type*} (A : Experiment X)

/-- The supremum may be infinite or unattained. -/
def Experiment.value (b z : ℝ) : EReal :=
  ⨆ x : X, ⨆ _ : A.cost x ≤ b, ⨆ _ : A.error x ≤ z, (A.score x : EReal)

/-- Infimum over actual successful witnesses. -/
def Experiment.actual (z t : ℝ) : EReal :=
  ⨅ x : X, ⨅ _ : A.error x ≤ z, ⨅ _ : t ≤ A.score x, (A.cost x : EReal)

/-- Inverse obtained by testing the supremum at each budget. -/
def Experiment.closed (z t : ℝ) : EReal :=
  ⨅ b : ℝ, ⨅ _ : (t : EReal) ≤ A.value b z, (b : EReal)

/-- The budgets satisfying a necessary numerical inequality. -/
def necessaryBudget (D : Set ℝ) (f : ℝ → ℝ) (l u : ℝ) : EReal :=
  ⨅ b : ℝ, ⨅ _ : b ∈ D, ⨅ _ : l-u ≤ f b, (b : EReal)

end BoundaryDomains.Bounds
