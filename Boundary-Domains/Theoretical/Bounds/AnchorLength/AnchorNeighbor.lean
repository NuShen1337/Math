import Statement.Bounds.Anchors.AspectData
import Theoretical.Bounds.Labels.LabelDistances

/-! # The anchor set is adjacent to all signed data and all other anchors -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ ε : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b Φ : ℝ} {A : Chart V B}

theorem anchor_neighbors [Fintype V] (j : Fin (B+1)) :
    ((univ : Finset (Fin (B+1) ⊕ V × Bool)).erase (.inl j)).card =
      B + 2 * Fintype.card V := by
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin]
  omega

theorem sign_distance {x y : Space B} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h : ⟪x,y⟫_ℝ = 0) {α ζ : ℝ} (ha : α^2 = (1+ζ)/2) (hb : b^2 = ζ/4) :
    ‖α • x - α • y‖^2 + 4*b^2 = (1+ζ)+ζ := by
  rw [← smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,ha,
    norm_sub_sq_real,hx,hy,h,hb]
  ring

end BoundaryDomains.Bounds.Anchor
