import Theoretical.Foundations.Quantifiers.CostConvergence

/-! # Disappearance of witnesses and escape to unbounded order -/

noncomputable section
namespace BoundaryDomains

open Finset Filter Topology
open scoped Classical ComplexOrder

variable {V : Type*} [Fintype V] {E : V → V → Prop} {F : Coeff} {τ : ℝ}

theorem unbounded_alternatives :
    (⨆ z : ℝ, ⨆ _ : 0 < z, cost F E z τ) = ⊤ ↔
      (∃ w : ℝ, 0 < w ∧ ∀ z : ℝ, 0 < z → z ≤ w → cost F E z τ = ⊤) ∨ Escapes F E τ := by
  rw [escape_iff_positive_cost]
  constructor
  · intro h
    by_cases hf : ∀ z : ℝ, 0 < z → cost F E z τ < ⊤
    · exact .inr ⟨hf,h⟩
    push Not at hf
    obtain ⟨w,hw,he⟩ := hf
    exact .inl ⟨w,hw,fun z _ hz => top_unique (he.trans (cost_anti F E hz le_rfl))⟩
  rintro (⟨w,hw,he⟩|⟨_,h⟩)
  · apply top_unique
    rw [← he w hw le_rfl]
    exact le_iSup₂ (f := fun z : ℝ => fun _ : 0 < z => cost F E z τ) w hw
  exact h

end BoundaryDomains
