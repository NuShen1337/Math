import Theoretical.Foundations.GameRepair.ImageStep

/-! # Orthogonal error increments add as squares -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

theorem orthogonal_cost (h : Aᴴ*B = 0) : ‖A+B‖^2 ≤ ‖A‖^2 + ‖B‖^2 := by
  have hr := congrArg Matrix.conjTranspose h
  rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_zero] at hr
  have hs := norm_add_le (Aᴴ*A) (Bᴴ*B)
  have he : (A+B)ᴴ*(A+B) = Aᴴ*A+Bᴴ*B := by
    rw [conjTranspose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,h,hr,add_zero,zero_add]
  rw [← he,l2_opNorm_conjTranspose_mul_self,l2_opNorm_conjTranspose_mul_self,
    l2_opNorm_conjTranspose_mul_self] at hs
  simpa only [sq] using hs

theorem ImageOf.accumulated (hx : ImageOf B P Q z) (hb : IsProjection B)
    (hp : IsProjection P) (hr : B*R = 0) (hR : IsProjection R)
    (he : ‖(1-R)*Q‖^2 ≤ ε) : ‖(1-R)*P‖^2 ≤ z^2 + ε := by
  have hr' : R*B = 0 := by
    have hn := congrArg Matrix.conjTranspose hr
    rwa [conjTranspose_mul,hb.hermitian,hR.hermitian,conjTranspose_zero] at hn
  have ho : (B*P)ᴴ*((1-R)*Q*P) = 0 := by
    rw [conjTranspose_mul,hb.hermitian,Matrix.mul_assoc,← Matrix.mul_assoc B,
      ← Matrix.mul_assoc B,Matrix.mul_sub,Matrix.mul_one,hr,sub_zero,hx.orth,
      Matrix.zero_mul,Matrix.mul_zero]
  have hi : B*P + (1-R)*Q*P = (1-R)*P := by
    have hs : (1-R)*B = B := by rw [Matrix.sub_mul,Matrix.one_mul,hr',sub_zero]
    rw [Matrix.mul_assoc (1-R),hx.action,← Matrix.mul_assoc (1-R),Matrix.mul_sub,
      Matrix.mul_one,hs,Matrix.sub_mul]
    abel
  have hu := orthogonal_cost ho
  rw [hi] at hu
  apply hu.trans
  refine add_le_add (pow_le_pow_left₀ (norm_nonneg _) hx.defect _) ?_
  have hs := (norm_mul_le ((1-R)*Q) P).trans
    (mul_le_of_le_one_right (norm_nonneg _) hp.norm_le_one)
  exact (pow_le_pow_left₀ (norm_nonneg _) hs _).trans he

end BoundaryDomains.Saturation
