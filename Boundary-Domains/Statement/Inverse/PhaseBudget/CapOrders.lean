import Statement.Inverse.PhaseBudget.BudgetWindow

/-! # First attainment and uniform attainment under one physical budget -/

noncomputable section
namespace BoundaryDomains.Phase

open Filter Topology Real Asymptotics
open scoped Classical ENat Matrix Matrix.Norms.L2Operator

variable {V W : Type} [Fintype V] [Fintype W] {E : V → V → Prop} {F : Coeff}
  {q r c C t z u δ : ℝ} {d D a b : ℕ}

def FirstOrders (E : V → V → Prop) (q δ : ℝ) : Prop :=
  ∀ F, (∀ z, 0 < z → z ≤ δ →
      cost F E z q = (leastOrder F E q z : ℕ∞) ∧
      IsLeast {d : ℕ | 0 < d ∧ optimum F E d z = q} (leastOrder F E q z)) ∧
    Tendsto (leastOrder F E q) (𝓝[>] 0) atTop ∧
    (fun z => log (leastOrder F E q z : ℝ)) =O[𝓝[>] 0] rate

def FullInterval (E : V → V → Prop) (q δ c : ℝ) : Prop :=
  ∀ᶠ D : ℕ in atTop, 0 < budgetWindow c D ∧ budgetWindow c D ≤ δ ∧
    ∃ d : ℕ, 0 < d ∧ d < D ∧
      ∀ F z, budgetWindow c D ≤ z → z ≤ δ →
        optimum F E d z = q ∧ capped F E D z = q

def PhaseBudget (E : V → V → Prop) (q δ : ℝ) : Prop :=
  FirstOrders E q δ ∧ ∃ c : ℝ, 0 < c ∧ ∀ r, 0 < r → r ≤ c → FullInterval E q δ r

end BoundaryDomains.Phase
