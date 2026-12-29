import Paper.Bounds.Anchors.FlatLabels
import Theoretical.Bounds.Signs.CodeBudget

/-! # A single logarithmic-dimensional code for all signs and colors -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

variable {L χ : ℕ} {u α : ℝ}

theorem label_system [Fintype V] (c : V → Fin χ) (hχ : 0 < χ) (hu : 0 < u) (h₁ : u ≤ 1) :
    ∃ (B : ℕ) (a : Fin (B+1) → Space B) (t : V → Bool → Space B),
      1/u ≤ (B:ℝ) ∧ (B:ℝ) ≤ (32/u^2)*χ*Real.log (2+Fintype.card V) ∧ Labels c u a t := by
  obtain ⟨B,hn,_,hb,hl,hh⟩ := dimension_budget (Fintype.card V) hχ hu h₁
  obtain ⟨g,hg⟩ := code V hu
  obtain ⟨a,t,h⟩ := flat_labels c g hu hb (width_positive _ _)
    ((coord_count _ _).trans hn) (width_large _ hu) hg
  exact ⟨B,a,t,hl,hh,h⟩

end BoundaryDomains.Bounds.Anchor
