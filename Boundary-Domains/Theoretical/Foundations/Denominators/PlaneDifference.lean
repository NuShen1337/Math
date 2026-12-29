import Theoretical.Foundations.Denominators.ColumnInverse

/-! # Controlling the two off-range components of a projection difference -/

noncomputable section
namespace BoundaryDomains.GridCost

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d r m n b N : ℕ} {A B : Block ℂ d r} {P Q : Square d}
variable {V : Type*} {E : V → V → Prop} {η z τ : ℝ}

theorem plane_square (hp : IsProjection P) (hq : IsProjection Q) :
    (P-Q)ᴴ*(P-Q) = ((1-Q)*P)ᴴ*((1-Q)*P) + ((1-P)*Q)*((1-P)*Q)ᴴ := by
  have ht := Bounds.complement hp
  have hs := Bounds.complement hq
  rw [conjTranspose_sub,hp.hermitian,hq.hermitian,conjTranspose_mul,conjTranspose_mul,
    hp.hermitian,hq.hermitian,ht.hermitian,hs.hermitian,Matrix.mul_assoc P,
    ← Matrix.mul_assoc (1-Q),hs.idem,← Matrix.mul_assoc ((1-P)*Q),
    Matrix.mul_assoc (1-P) Q Q,hq.idem]
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,hp.idem,hq.idem,
    Matrix.mul_assoc]
  abel

theorem plane_close (hp : IsProjection P) (hq : IsProjection Q) (hη : 0 ≤ η)
    (he : ‖(1-Q)*P‖ ≤ η) (hf : ‖(1-P)*Q‖ ≤ (4/3)*η) : ‖P-Q‖ ≤ 2*η := by
  have hu := norm_add_le (((1-Q)*P)ᴴ*((1-Q)*P)) (((1-P)*Q)*((1-P)*Q)ᴴ)
  rw [← plane_square hp hq,l2_opNorm_conjTranspose_mul_self,
    l2_opNorm_conjTranspose_mul_self] at hu
  have hv := l2_opNorm_mul ((1-P)*Q) ((1-P)*Q)ᴴ
  rw [l2_opNorm_conjTranspose] at hv
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have hh := pow_le_pow_left₀ (norm_nonneg _) he 2
  have hi := pow_le_pow_left₀ (norm_nonneg _) hf 2
  nlinarith [sq_nonneg η]

end BoundaryDomains.GridCost
