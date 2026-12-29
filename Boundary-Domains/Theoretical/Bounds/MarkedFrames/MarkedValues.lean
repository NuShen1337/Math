import Theoretical.Bounds.Anchors.SignAxis
import Theoretical.Bounds.MarkedFrames.ColumnInner
import Theoretical.Bounds.MarkedFrames.FrameTrace

/-! # Recovering norms and Frobenius squares from the distance matrix -/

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
    {P : Projections V d} {g : Index r → Space d}

theorem distance_matrix
    (h : ∀ v w i j, ‖Y.data v i-Y.data w j‖^2 = target A b ⟪g v,g w⟫_ℝ v w i j)
    (v w : V) :
    mark A b Y v w = (-2*b^2) • ((assemble g v)ᴴ * assemble g w) := by
  ext i j
  change change A b Y 0 ⟨v,i⟩ ⟨w,j⟩ false false = _
  rw [change_target (h _ _ _ _),Matrix.smul_apply,← column_inner,assemble_column,
    assemble_column]
  simp [sign]

theorem Represents.cross_norm (h : Represents A b Y P) (hb : 0 < b) (v w : V) :
    ‖P v * P w‖ = ‖mark A b Y v w‖ / (2*b^2) := by
  obtain ⟨X,hx,he,hm⟩ := h
  rw [← he,← he,frame_change (hx v) (hx w),hm,norm_scaled,mul_div_cancel_left₀ _ (by positivity)]

theorem Represents.cross_energy (h : Represents A b Y P) (v w : V) :
    energy (mark A b Y v w) = 4*b^4 * (P v * P w).trace := by
  obtain ⟨X,_,he,hm⟩ := h
  rw [← he,← he,trace_cross,hm,energy_scaled]

end BoundaryDomains.Bounds.Anchor
