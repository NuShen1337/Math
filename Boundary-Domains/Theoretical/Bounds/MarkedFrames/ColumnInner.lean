import Statement.Bounds.Anchors.MarkBlocks

/-! # The entries of a frame product are the inner products of its labelled columns -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {r : V → ℕ} {k l : ℕ}

theorem column_inner (X : Block ℝ d k) (Y : Block ℝ d l) (i : Fin k) (j : Fin l) :
    ⟪column X i,column Y j⟫_ℝ = (Xᴴ * Y) i j := by
  simp [column,PiLp.inner_apply,Matrix.mul_apply,Matrix.col,mul_comm]

theorem assemble_column (g : Index r → Space d) (v : V) (i : Fin (r v)) :
    column (assemble g v) i = g ⟨v,i⟩ :=
  rfl

theorem column_unit {X : Block ℝ d k} (h : Xᴴ*X = 1) (i : Fin k) :
    ‖column X i‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq,column_inner,h,Matrix.one_apply_eq,one_pow]

theorem assemble_frame {g : Index r → Space d} (hg : ∀ v, ‖g v‖ = 1)
    (ho : ∀ v i j, i ≠ j → ⟪g ⟨v,i⟩,g ⟨v,j⟩⟫_ℝ = 0) (v : V) :
    (assemble g v)ᴴ * assemble g v = 1 := by
  ext i j
  rw [← column_inner,assemble_column,assemble_column,Matrix.one_apply]
  by_cases he : i = j
  · subst j
    simp [hg]
  simp [he,ho v i j he]

end BoundaryDomains.Bounds.Anchor
