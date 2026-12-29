import Statement.Bounds.Anchors.AnchorData

/-! # The aspect constraint on every pair of the constructed point table -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

variable {L χ : ℕ} {u α : ℝ}

def anchor (Y : Points V B m) : Fin (B+1) → Space m := Fin.cases Y.origin Y.tip

def AllDistances (Φ : ℝ) (Y : Points V B m) : Prop :=
  (∀ j k, j ≠ k → ‖anchor Y j - anchor Y k‖^2 ∈ Set.Icc (1:ℝ) (Φ^2)) ∧
  (∀ j v i, ‖anchor Y j - Y.data v i‖^2 ∈ Set.Icc (1:ℝ) (Φ^2)) ∧
  ∀ v w i j, (v,i) ≠ (w,j) →
    ‖Y.data v i - Y.data w j‖^2 ∈ Set.Icc (1:ℝ) (Φ^2)

end BoundaryDomains.Bounds.Anchor
