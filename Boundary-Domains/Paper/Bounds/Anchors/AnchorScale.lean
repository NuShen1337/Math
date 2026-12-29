import Paper.Bounds.Anchors.LabelSystem
import Theoretical.Bounds.Labels.RescaleChart
import Theoretical.Bounds.Labels.LabelSize

/-! # Labels and a simplex of the prescribed radius with an explicit dimension bound -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

variable {L χ : ℕ} {u α : ℝ}

variable {ζ : ℝ} [Fintype V]

theorem labels_simplex (c : V → Fin χ) (hχ : 0 < χ) (hz : 0 < ζ)
    (hα : 0 < α) (ha : α^2 = (1+ζ)/2) (hb : b^2 = ζ/4) (hu : u = b^2/(1+ζ)) :
    ∃ (B : ℕ) (a : Fin (B+1) → Space B) (t : V → Bool → Space B),
      (1+ζ)/ζ ≤ (B:ℝ) ∧ (B:ℝ) ≤ (32/u^2)*χ*Real.log (2+Fintype.card V) ∧
      Labels c u a t ∧ (∑ j, α • a j) = 0 ∧ (∀ j, ‖α • a j‖ = α) ∧
      (∀ i j, i ≠ j → ‖α • a i - α • a j‖^2 = (1+ζ)*(1+1/(B:ℝ))) ∧
      (∀ j v i, |⟪α⁻¹ • (α • a j),t v i⟫_ℝ| < u) ∧
      ∃ A : Chart V B, (∀ i, A.axis i = α • a i.succ - α • a 0) ∧
        ∀ v i, A.label v i = α • t v i - α • a 0 := by
  obtain ⟨hp,h₁,_,hl⟩ := reserve_size hz hb hu
  obtain ⟨B,a,t,hB,hb',h⟩ := label_system c hχ hp h₁
  obtain ⟨hs,hr,hd,he⟩ := h.scale_simplex hα
  refine ⟨B,a,t,hl.trans hB,hb',h,hs,hr,?_,he,h.chart hα⟩
  intro i j hij
  rw [hd i j hij,ha]
  ring

end BoundaryDomains.Bounds.Anchor
