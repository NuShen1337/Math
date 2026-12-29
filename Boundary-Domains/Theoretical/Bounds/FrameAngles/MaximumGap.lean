import Theoretical.Bounds.FrameAngles.SquareParts

/-! # The norm of a difference equals the larger of the two directed gaps -/

noncomputable section
namespace BoundaryDomains.Bounds.FrameCode

open Matrix GridCost Capacity
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

variable {d r N : ℕ} {P Q : Square d} {A B : Block ℂ d r} {η : ℝ}

theorem part_le (hp : IsProjection P) (Q : Square d) : ‖(1-Q)*P‖ ≤ ‖P-Q‖ := by
  have h : (1-Q)*P = (P-Q)*P := by rw [Matrix.sub_mul,Matrix.sub_mul,Matrix.one_mul,hp.idem]
  rw [h]
  exact (l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hp.norm_le_one)

theorem maximum_gap (hp : IsProjection P) (hq : IsProjection Q) :
    ‖P-Q‖ = max ‖(1-Q)*P‖ ‖(1-P)*Q‖ := by
  refine le_antisymm ?_ (max_le (part_le hp Q) ((part_le hq P).trans_eq (norm_sub_rev _ _)))
  let m := max ‖(1-Q)*P‖ ‖(1-P)*Q‖
  have hm : 0 ≤ m := le_trans (norm_nonneg _) (le_max_left _ _)
  apply bound hm
  intro x
  have h₁ : ‖toEuclideanLin ((1-Q)*P) x‖ ≤ m*‖toEuclideanLin P x‖ :=
    (input_part hp _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have h₂ : ‖toEuclideanLin (((1-P)*Q)ᴴ) x‖ ≤ m*‖toEuclideanLin (1-P) x‖ := by
    have ht := input_part (Bounds.complement hp) Q x
    have he : ((1-P)*Q)ᴴ = Q*(1-P) := by
      rw [conjTranspose_mul,(Bounds.complement hp).hermitian,hq.hermitian]
    rw [← he,l2_opNorm_conjTranspose] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hm (norm_nonneg _))).mp
  rw [partition_difference hp hq]
  refine (add_le_add (pow_le_pow_left₀ (norm_nonneg _) h₁ 2)
    (pow_le_pow_left₀ (norm_nonneg _) h₂ 2)).trans_eq ?_
  rw [mul_pow,mul_pow,mul_pow,← mul_add,partition_norm hp]

end BoundaryDomains.Bounds.FrameCode
