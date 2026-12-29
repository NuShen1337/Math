import Paper.Bounds.Anchors.LabelChart
import Theoretical.Bounds.Labels.AspectPairs
import Paper.Bounds.Anchors.BuildPoints

/-! # The input point table satisfies the aspect constraint on tested and untested pairs -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

variable {L χ : ℕ} {u α : ℝ}

variable {ζ Φ : ℝ} {c : V → Fin χ} {a : Fin (B+1) → Space B} {t : V → Bool → Space B}

theorem aspect_input (h : Labels c u a t) (hz : 0 < ζ) (hΦ : ζ ≤ min 1 (Φ^2-1)/8)
    (ha : α^2 = (1+ζ)/2) (hα : 0 < α) (hb : b^2 = ζ/4) (hu : u = b^2/(1+ζ))
    (hB : (1+ζ)/ζ ≤ (B:ℝ)) {g : V → Space d} (hg : ∀ v, ‖g v‖ = 1)
    {A : Chart V B} (hA : ∀ i, A.axis i = α • a i.succ - α • a 0)
    (ht : ∀ v i, A.label v i = α • t v i - α • a 0) :
    ∃ Y : Points V B (B+d), Anchored A b Y ∧ AllDistances Φ Y ∧
      ∀ v w i j, ‖Y.data v i - Y.data w j‖^2 = target A b ⟪g v,g w⟫_ℝ v w i j := by
  obtain ⟨Y,hy,he⟩ := build_points A b hg
  obtain ⟨h₁,h₂,h₃⟩ := h.all_pairs hz hΦ ha hα hb hu hB hg
  refine ⟨Y,hy,⟨?_,?_,?_⟩,he⟩
  · intro j k hjk
    rw [anchor_pair hy hA]
    exact h₁ _ _ hjk
  · intro j v i
    rw [anchor_data hy hA ht]
    exact h₂ _ _ _
  intro v w i j hij
  rw [he,target,ht,ht,based_difference]
  exact h₃ _ _ _ _ hij

end BoundaryDomains.Bounds.Anchor
