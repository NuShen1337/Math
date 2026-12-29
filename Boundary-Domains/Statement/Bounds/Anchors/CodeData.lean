import Statement.Bounds.Anchors.AnchorData

/-! # A unit simplex and its labels, with strict separation conditions -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

variable {L χ : ℕ} {u α : ℝ}

structure Labels (c : V → Fin χ) (u : ℝ) (a : Fin (B+1) → Space B)
    (t : V → Bool → Space B) : Prop where
  dimension : 0 < B
  centered : ∑ j, a j = 0
  unit : ∀ j, ‖a j‖ = 1
  simplex : ∀ i j, i ≠ j → ⟪a i,a j⟫_ℝ = -1/(B:ℝ)
  norm : ∀ v i, ‖t v i‖ = 1
  orthogonal : ∀ v w i j, c v ≠ c w ∨ i ≠ j → ⟪t v i,t w j⟫_ℝ = 0
  separated : ∀ v w i j, (v,i) ≠ (w,j) → |⟪t v i,t w j⟫_ℝ| < u
  overlap : ∀ j v i, |⟪a j,t v i⟫_ℝ| < u

end BoundaryDomains.Bounds.Anchor
