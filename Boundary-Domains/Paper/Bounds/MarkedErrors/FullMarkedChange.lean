import Theoretical.Bounds.MarkedFrames.MarkedValues

/-! # Recovery of a whole rectangular residual against a nonzero target -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ ε : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b Φ : ℝ}
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {k l : ℕ} {r : V → ℕ}

variable {A : Chart (Index r) B} {Y : Points (Index r) B m} {g : Index r → Space d}

theorem marked_change
    (h : ∀ v w i j, ‖Y.data v i-Y.data w j‖^2 = target A b ⟪g v,g w⟫_ℝ v w i j)
    (v w : V) (X : Block ℝ (r v) (r w)) :
    (Matrix.of fun i j => change A b Y (X i j) ⟨v,i⟩ ⟨w,j⟩ false false) =
      (-2*b^2) • ((assemble g v)ᴴ * assemble g w-X) := by
  ext i j
  rw [Matrix.of_apply,change_target (h _ _ _ _),Matrix.smul_apply,Matrix.sub_apply,
    ← column_inner,assemble_column,assemble_column]
  simp [sign]

end BoundaryDomains.Bounds.Anchor
