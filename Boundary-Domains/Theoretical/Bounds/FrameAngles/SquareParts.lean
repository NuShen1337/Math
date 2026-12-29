import Theoretical.Bounds.KernelPacking.Operators
import Theoretical.Foundations.Denominators.PlaneDifference

/-! # Two orthogonal components of a projection difference -/

noncomputable section
namespace BoundaryDomains.Bounds.FrameCode

open Matrix GridCost Capacity
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

variable {d r N : ℕ} {P Q : Square d} {A B : Block ℂ d r} {η : ℝ}

theorem square_parts (P Q : Square d) (x : EuclideanSpace ℂ (Fin d)) :
    ‖toEuclideanLin P x‖^2 + ‖toEuclideanLin Q x‖^2 =
      ⟪x,toEuclideanLin (Pᴴ*P + Qᴴ*Q) x⟫_ℝ := by
  rw [map_add,LinearMap.add_apply,inner_add_right,squares,squares]

theorem partition_norm (hp : IsProjection P) (x : EuclideanSpace ℂ (Fin d)) :
    ‖toEuclideanLin P x‖^2 + ‖toEuclideanLin (1-P) x‖^2 = ‖x‖^2 := by
  have h := Bounds.complement hp
  rw [square_parts,hp.hermitian,hp.idem,h.hermitian,h.idem,add_sub_cancel,
    act_one,real_inner_self_eq_norm_sq]

theorem partition_difference (hp : IsProjection P) (hq : IsProjection Q)
    (x : EuclideanSpace ℂ (Fin d)) :
    ‖toEuclideanLin (P-Q) x‖^2 =
      ‖toEuclideanLin ((1-Q)*P) x‖^2 + ‖toEuclideanLin (((1-P)*Q)ᴴ) x‖^2 := by
  rw [square_parts,conjTranspose_conjTranspose,← plane_square hp hq,squares]

theorem input_part (hp : IsProjection P) (Q : Square d)
    (x : EuclideanSpace ℂ (Fin d)) :
    ‖toEuclideanLin (Q*P) x‖ ≤ ‖Q*P‖ * ‖toEuclideanLin P x‖ := by
  have h := act (Q*P) (toEuclideanLin P x)
  rwa [← Cycle.apply_twice,Matrix.mul_assoc,hp.idem] at h

end BoundaryDomains.Bounds.FrameCode
