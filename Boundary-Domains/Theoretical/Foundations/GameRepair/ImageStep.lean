import Statement.Foundations.GameRepair.RepairData
import Theoretical.Foundations.Corners.CornerLift

/-! # The action of a full-rank image projector -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

theorem image_action (he : IsProjection E) (hq : IsProjection Q) (hr : Q.rank = P.rank)
    (hL : E*Q = Q) (hp : P*A = A) (ha : E*A = Q) : Q*P = E*P := by
  have hi : Q.mulVecLin.range ≤ (E*P).mulVecLin.range := by
    have hb : E*P*A = Q := by rw [Matrix.mul_assoc,hp,ha]
    rw [← hb,mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have hl : (E*P).rank ≤ Q.rank := by rw [hr]; exact rank_mul_le_right _ _
  have hrange := Submodule.eq_of_le_of_finrank_le hi hl
  have ht := hq.mul_eq_of_range hrange.ge
  rwa [← Matrix.mul_assoc,he.reverse hq hL] at ht

theorem image_exists (hb : IsProjection B) (hp : IsProjection P)
    (hc : ‖B*P‖ ≤ z) (hu : z < 1) : ∃ Q, ImageOf B P Q z := by
  have he := Residual.complement hb
  have hn : ‖(1-(1-B))*P‖ ≤ z := by rwa [sub_sub_cancel]
  obtain ⟨Q,A,hq,hr,hL,ha,hA,hl⟩ := project_to_corner he hp hn hu
  refine ⟨Q,hq,hr,?_,image_action he hq hr hL ha hA,hc,A,ha,hA,hl⟩
  rw [Matrix.sub_mul,Matrix.one_mul] at hL
  exact sub_eq_self.mp hL

end BoundaryDomains.Saturation
