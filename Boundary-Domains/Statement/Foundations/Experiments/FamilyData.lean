import Statement.Foundations.Experiments.Model

/-! # Bounded scores under a cost cap and an error window -/

noncomputable section
namespace BoundaryDomains

/-- Budgets are indexed from zero. A positive cost cap can use index D-1. -/
structure Family where
  f : ℕ → ℝ → ℝ
  lower : ℝ
  upper : ℝ
  bounds : ∀ d z, 0 ≤ z → lower ≤ f d z ∧ f d z ≤ upper
  cap : ∀ z, 0 ≤ z → Monotone (fun d => f d z)
  window : ∀ d, MonotoneOn (f d) (Set.Ici 0)

abbrev PositiveWindow := Set.Ioi (0:ℝ)

/-- A realization carries measurements. Costs are measured in positive units. -/
structure Measurements (X : Type*) where
  cost : X → ℕ
  error : X → ℝ
  score : X → ℝ

variable (A : Family) {X : Type*} (R : Measurements X)

def Family.base (d : ℕ) := A.f d 0
def Family.localLimit (d : ℕ) : ℝ := ⨅ z : PositiveWindow, A.f d z
def Family.allOrders (z : ℝ) : ℝ := ⨆ d, A.f d z
def Family.exactValue : ℝ := ⨆ d, A.base d
def Family.boundedValue : ℝ := ⨆ d, A.localLimit d
def Family.limitValue : ℝ := ⨅ z : PositiveWindow, A.allOrders z

/-- Subtract the reference score for the very same budget. -/
def Family.gain (c : ℕ → ℝ) (z : ℝ) : ℝ := ⨆ d, (A.f d z - c d)

/-- Scores attainable in all positive windows but at no uniform budget. -/
def Measurements.escape : Set ℝ :=
  {t | (∀ z : ℝ, 0 < z → ∃ x, R.error x ≤ z ∧ t ≤ R.score x) ∧
       ∀ d : ℕ, ∃ z : ℝ, 0 < z ∧ ∀ x, R.cost x ≤ d+1 → R.error x ≤ z → R.score x < t}

end BoundaryDomains
