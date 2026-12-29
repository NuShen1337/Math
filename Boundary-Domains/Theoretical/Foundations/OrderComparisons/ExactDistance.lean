import Theoretical.Foundations.Denominators.PlaneDifference
import Mathlib.Analysis.CStarAlgebra.GelfandDuality

/-! # Distance between two projections and their one-sided errors -/

noncomputable section
namespace BoundaryDomains.OrderAudit

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d : ℕ} {V : Type*} {P Q : Square d}

theorem projection_distance (hp : IsProjection P) (hq : IsProjection Q) :
    ‖P-Q‖ = max ‖(1-Q)*P‖ ‖(1-P)*Q‖ := by
  let A := (1-Q)*P
  let B := (1-P)*Q
  have hz : A*B = 0 := by
    have h : P*(1-P) = 0 := by rw [Matrix.mul_sub,Matrix.mul_one,hp.idem,sub_self]
    dsimp [A,B]
    rw [Matrix.mul_assoc,← Matrix.mul_assoc P,h,Matrix.zero_mul,Matrix.mul_zero]
  have he : Aᴴ*A*(B*Bᴴ) = 0 := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc A,hz,Matrix.zero_mul,Matrix.mul_zero]
  have hs := (isHermitian_conjTranspose_mul_self A).isSelfAdjoint.norm_add_eq_max
    (isHermitian_mul_conjTranspose_self B).isSelfAdjoint he
  have hb := l2_opNorm_conjTranspose_mul_self Bᴴ
  rw [conjTranspose_conjTranspose,l2_opNorm_conjTranspose] at hb
  rw [← show (P-Q)ᴴ*(P-Q) = Aᴴ*A+B*Bᴴ from GridCost.plane_square hp hq,
    l2_opNorm_conjTranspose_mul_self,l2_opNorm_conjTranspose_mul_self,hb] at hs
  change ‖P-Q‖ = max ‖A‖ ‖B‖
  rcases le_total ‖A‖ ‖B‖ with h|h
  · rw [max_eq_right h]
    rw [max_eq_right (mul_self_le_mul_self (norm_nonneg _) h)] at hs
    nlinarith [norm_nonneg (P-Q),norm_nonneg B]
  rw [max_eq_left h]
  rw [max_eq_left (mul_self_le_mul_self (norm_nonneg _) h)] at hs
  nlinarith [norm_nonneg (P-Q),norm_nonneg A]

end BoundaryDomains.OrderAudit
