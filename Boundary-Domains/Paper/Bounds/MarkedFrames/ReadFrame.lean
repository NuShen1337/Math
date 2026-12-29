import Paper.Bounds.Anchors.ReadPoints
import Theoretical.Bounds.MarkedFrames.MarkedValues
import Theoretical.Bounds.MarkedFrames.RealSupport

/-! # Reconstructing a projection table from labelled point distances -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {r : V → ℕ} {k l : ℕ}

variable {A : Chart (Index r) B} {Y : Points (Index r) B m}

theorem read_frame (hb : 0 < b) (h : Marked A b Y) :
    B ≤ m ∧ ∃ P : Projections V (m-B), Represents A b Y P := by
  obtain ⟨hm,g,hg,he⟩ := read_points hb h.1
  have ho (v : V) (i j : Fin (r v)) (hij : i ≠ j) : ⟪g ⟨v,i⟩,g ⟨v,j⟩⟫_ℝ = 0 := by
    have hz := h.2 v i j hij
    rw [distance_matrix he,Matrix.smul_apply,← column_inner,assemble_column,assemble_column,
        smul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by
      exact mul_ne_zero (by norm_num) (pow_ne_zero _ hb.ne'))
  exact ⟨hm,fun v => assemble g v*(assemble g v)ᴴ,assemble g,assemble_frame hg ho,
    fun _ => rfl,distance_matrix he⟩

end BoundaryDomains.Bounds.Anchor
