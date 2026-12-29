import Theoretical.Bounds.FrameAngles.SquareParts
import Theoretical.Foundations.Denominators.RangeDistance

/-! # Lower singular bound and a sharp estimate on the inverse restricted to the range -/

noncomputable section
namespace BoundaryDomains.Bounds.FrameCode

open Matrix GridCost Capacity
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

variable {d r N : ℕ} {P Q : Square d} {A B : Block ℂ d r} {η : ℝ}

theorem stretch (ha : Aᴴ*A = 1) (he : ‖A-B‖ ≤ η)
    (x : EuclideanSpace ℂ (Fin r)) :
    (1-η)*‖x‖ ≤ ‖toEuclideanLin B x‖ := by
  have hd : ‖Aᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact Bounds.ortho_norm ha
  have hb : ‖x‖ ≤ ‖toEuclideanLin A x‖ := by
    have hx : toEuclideanLin (Aᴴ*A) x = toEuclideanLin Aᴴ (toEuclideanLin A x) :=
      DFunLike.congr_fun (toLpLin_mul 2 2 2 Aᴴ A) x
    have hh : ‖toEuclideanLin Aᴴ (toEuclideanLin A x)‖ ≤ ‖Aᴴ‖ * ‖toEuclideanLin A x‖ :=
      l2_opNorm_mulVec Aᴴ (toEuclideanLin A x)
    rw [← hx,ha,act_one] at hh
    exact hh.trans (mul_le_of_le_one_left (norm_nonneg _) hd)
  have h : ‖toEuclideanLin (A-B) x‖ ≤ η*‖x‖ :=
    (l2_opNorm_mulVec (A-B) x).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  rw [map_sub,LinearMap.sub_apply] at h
  linarith [norm_sub_norm_le (toEuclideanLin A x) (toEuclideanLin B x)]

theorem restricted_inverse (ha : Aᴴ*A = 1) (he : ‖A-B‖ ≤ η) (ht : η < 1)
    {R : Block ℂ r d} (hq : IsProjection Q) (hr : B*R=Q) :
    ‖R‖ ≤ 1/(1-η) := by
  have h : ‖Aᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact Bounds.ortho_norm ha
  have hx := (l2_opNorm_mul Aᴴ (A*R)).trans (mul_le_of_le_one_left (norm_nonneg _) h)
  rw [← Matrix.mul_assoc,ha,Matrix.one_mul] at hx
  have hu := (l2_opNorm_mul (A-B) R).trans
    (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  rw [Matrix.sub_mul,hr] at hu
  rw [le_div_iff₀ (sub_pos.mpr ht)]
  linarith [hq.norm_le_one,norm_sub_norm_le (A*R) Q]

end BoundaryDomains.Bounds.FrameCode
