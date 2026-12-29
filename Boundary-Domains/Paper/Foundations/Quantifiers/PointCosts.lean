import Theoretical.Foundations.Quantifiers.GaussianDensity
import Theoretical.Foundations.Quantifiers.BudgetClosure

/-! # Positive-window costs at every target including endpoints -/

noncomputable section
namespace BoundaryDomains

open Filter Topology
open scoped ENat

variable {V : Type*} [Fintype V] {E : V → V → Prop}
variable {τ z w : ℝ} {F H : Coeff} {b d : ℕ}

theorem rational_positive_cost (E : V → V → Prop) (τ : ℝ) :
    (⨆ z : ℝ, ⨆ _ : 0 < z, cost .rational E z τ) = cost .real E 0 τ := by
  exact cost_at_closure (fun _ h => rational_closure h) (fun _ h _ hz => h.rational_of_real hz)

theorem gaussian_positive_cost (E : V → V → Prop) (τ : ℝ) :
    (⨆ z : ℝ, ⨆ _ : 0 < z, cost .gaussian E z τ) = cost .complex E 0 τ := by
  exact cost_at_closure (fun _ h => close_fixed_order h) (fun _ h _ hz => h.gaussian_of_complex hz)

theorem point_costs (E : V → V → Prop) (τ : ℝ) :
    (⨆ z : ℝ, ⨆ _ : 0 < z, cost .complex E z τ) = cost .complex E 0 τ ∧
    (⨆ z : ℝ, ⨆ _ : 0 < z, cost .rational E z τ) = cost .real E 0 τ ∧
    (⨆ z : ℝ, ⨆ _ : 0 < z, cost .gaussian E z τ) = cost .complex E 0 τ ∧
    (⨆ z : ℝ, ⨆ _ : 0 < z, cost .real E z τ) = cost .real E 0 τ := by
  exact ⟨complex_positive_cost E τ,rational_positive_cost E τ,
    gaussian_positive_cost E τ,real_positive_cost E τ⟩

end BoundaryDomains
