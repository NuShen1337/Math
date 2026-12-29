import Theoretical.Bounds.Flow.CrossFrames

/-! # The cost of the lift in operator norm -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

theorem cover_distance (hx : 0 ≤ x) (ha : Aᴴ*A = 1) (hc : Cᴴ*C = x • (1 : Square k)) :
    ‖cover x A C - padRows n A‖ ≤ x + Real.sqrt x := by
  let u := Real.sqrt (1+x)
  have hu : 0 < u := by unfold u;positivity
  have heu : u^2 = 1+x := Real.sq_sqrt (by positivity)
  have hu1 : 1 ≤ u := by nlinarith
  have hu2 : u-1 ≤ x := by nlinarith
  have hv : u • cover x A C = padRows n A + bottom d C := by
    unfold cover
    exact smul_inv_smul₀ hu.ne' _
  have he : cover x A C - padRows n A = bottom d C - (u-1) • cover x A C := by
    rw [sub_smul,hv,one_smul]
    abel
  rw [he,add_comm x]
  apply (norm_sub_le _ _).trans
  refine add_le_add (bottom_bound d hx hc) ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  exact (mul_le_of_le_one_right (by linarith) (frame_contraction (cover_iso hx ha hc))).trans hu2

theorem projection_distance {B : Block ℂ d k} (ha : Aᴴ*A = 1) (hb : Bᴴ*B = 1) :
    ‖A*Aᴴ-B*Bᴴ‖ ≤ 2*‖A-B‖ := by
  have he : A*Aᴴ-B*Bᴴ = (A-B)*Aᴴ + B*(A-B)ᴴ := by
    rw [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub]
    abel
  rw [he,two_mul]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · refine (l2_opNorm_mul _ _).trans ?_
    rw [l2_opNorm_conjTranspose]
    exact mul_le_of_le_one_right (norm_nonneg _) (frame_contraction ha)
  refine (l2_opNorm_mul _ _).trans ?_
  rw [l2_opNorm_conjTranspose]
  exact mul_le_of_le_one_left (norm_nonneg _) (frame_contraction hb)

theorem cover_projection (hx : 0 ≤ x) (ha : Aᴴ*A = 1) (hc : Cᴴ*C = x • (1 : Square k)) :
    ‖cover x A C * (cover x A C)ᴴ - extend n (A*Aᴴ)‖ ≤ 2*(x + Real.sqrt x) := by
  rw [← up_projection]
  refine (projection_distance (cover_iso hx ha hc) ((up_gram n A A).trans ha)).trans ?_
  exact mul_le_mul_of_nonneg_left (cover_distance hx ha hc) (by norm_num)

end BoundaryDomains.Bounds.Flow
