import Paper.Bounds.Anchors.BuildPoints
import Theoretical.Bounds.MarkedFrames.MarkedValues
import Theoretical.Bounds.MarkedFrames.RealSupport

/-! # Every prescribed-rank real projection table yields the marked distance output -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {r : V → ℕ} {k l : ℕ}

theorem plot_frame (A : Chart (Index r) B) (b : ℝ) {P : Projections V d}
    (hp : ∀ v, IsProjection (P v)) (hr : ∀ v, (P v).rank = r v) :
    ∃ Y : Points (Index r) B (B+d), Marked A b Y ∧ Represents A b Y P := by
  obtain ⟨X,hx,hp'⟩ := support_table hp hr
  let g := fun v : Index r => column (X v.1) v.2
  have hg (v) : ‖g v‖ = 1 := column_unit (hx _) _
  obtain ⟨Y,hY,he⟩ := build_points A b hg
  have hX (v) : assemble g v = X v := rfl
  have hd (v w) : mark A b Y v w = (-2*b^2) • ((X v)ᴴ * X w) := by
    rw [distance_matrix he,hX,hX]
  refine ⟨Y,⟨hY,?_⟩,X,hx,hp',hd⟩
  intro v i j hij
  rw [hd,hx,Matrix.smul_apply,Matrix.one_apply,ite_eq_right_iff.mpr (fun h => (hij h).elim),smul_zero]

end BoundaryDomains.Bounds.Anchor
