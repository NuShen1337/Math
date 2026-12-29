import Theoretical.Foundations.Quantifiers.PointCostComparison

/-! # A bounded right limit yields one strict witness -/

noncomputable section
namespace BoundaryDomains

open Filter Topology
open scoped ENat

variable {V : Type*} [Fintype V] {E : V → V → Prop}
variable {τ z w : ℝ} {F H : Coeff} {b d : ℕ}

theorem strict_cost_of_window_budget
    (hc : ∀ d, (∀ z : ℝ, 0 < z → Reaches F E z τ d) → Reaches H E 0 τ d)
    (hf : ∀ z : ℝ, 0 < z → cost F E z τ ≤ b) :
    cost H E 0 τ ≤ b := by
  obtain ⟨d,hd,hr⟩ := order_of_window_budget hf
  exact cost_le_iff.mpr ⟨d,hd,hc d hr⟩

theorem cost_at_closure
    (hc : ∀ d, (∀ z : ℝ, 0 < z → Reaches F E z τ d) → Reaches H E 0 τ d)
    (ha : ∀ d, Reaches H E 0 τ d → ∀ z : ℝ, 0 < z → Reaches F E z τ d) :
    (⨆ z : ℝ, ⨆ _ : 0 < z, cost F E z τ) = cost H E 0 τ := by
  refine le_antisymm (iSup_le fun z => iSup_le fun hz =>
    cost_le_of_transfer fun d h => ha d h z hz) ?_
  let x : ℕ∞ := ⨆ z : ℝ, ⨆ _ : 0 < z, cost F E z τ
  change cost H E 0 τ ≤ x
  by_cases hx : x = ⊤
  · exact hx.symm ▸ le_top
  have hf : ∀ z : ℝ, 0 < z → cost F E z τ ≤ x.toNat := by
    intro z hz
    rw [ENat.natCast_toNat hx]
    exact le_iSup₂ (f := fun z : ℝ => fun _ : 0 < z => cost F E z τ) z hz
  exact (strict_cost_of_window_budget hc hf).trans (ENat.natCast_toNat hx).le

theorem complex_positive_cost (E : V → V → Prop) (τ : ℝ) :
    (⨆ z : ℝ, ⨆ _ : 0 < z, cost .complex E z τ) = cost .complex E 0 τ := by
  exact cost_at_closure (fun _ h => close_fixed_order h) (fun _ h _ hz => h.relax hz.le le_rfl)

theorem real_positive_cost (E : V → V → Prop) (τ : ℝ) :
    (⨆ z : ℝ, ⨆ _ : 0 < z, cost .real E z τ) = cost .real E 0 τ := by
  refine cost_at_closure ?_ (fun _ h _ hz => h.relax hz.le le_rfl)
  intro d h
  exact close_fixed_order_in (isClosed_eq Complex.continuous_im continuous_const)
    (fun _ hx => hx) h

end BoundaryDomains
