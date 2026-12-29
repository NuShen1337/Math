import Theoretical.Bounds.Flow.Vertical

/-! # Normalized frames after adding the correcting rows -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

theorem cover_gram (x : ℝ) (A : Block ℂ d k) (C : Block ℂ n k)
    (B : Block ℂ d m) (D : Block ℂ n m) :
    (cover x A C)ᴴ * cover x B D =
      ((Real.sqrt (1+x))⁻¹ * (Real.sqrt (1+x))⁻¹) • (Aᴴ*B + Cᴴ*D) := by
  rw [cover,cover,Matrix.conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,conjTranspose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,up_gram,
    up_down,down_up,down_gram,add_zero,zero_add]

theorem cover_iso (hx : 0 ≤ x) (ha : Aᴴ*A = 1) (hc : Cᴴ*C = x • (1 : Square k)) :
    (cover x A C)ᴴ * cover x A C = 1 := by
  rw [cover_gram,ha,hc,← mul_inv,Real.mul_self_sqrt (by positivity),
    show (1 : Square k)+ x • (1 : Square k) = (1+x) • (1 : Square k) by rw [add_smul,one_smul],
    inv_smul_smul₀ (show 1+x ≠ 0 by positivity)]

theorem cover_orth (x : ℝ) (h : Aᴴ*B + Cᴴ*D = 0) :
    (cover x A C)ᴴ * cover x B D = 0 := by
  rw [cover_gram,h,smul_zero]

theorem bottom_bound (d : ℕ) (hx : 0 ≤ x) (hc : Cᴴ*C = x • (1 : Square k)) :
    ‖bottom d C‖ ≤ Real.sqrt x := by
  apply Real.le_sqrt_of_sq_le
  rw [sq,← l2_opNorm_conjTranspose_mul_self,down_gram,hc,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg hx]
  exact mul_le_of_le_one_right hx (projection_one k).norm_le_one

end BoundaryDomains.Bounds.Flow
