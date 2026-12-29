import Theoretical.Inverse.SoftReward.GramLoss
import Theoretical.Inverse.Dimension.CutKernel

/-! # The quadratic test on the kernel of its residual -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : Game n q}

variable {D : Scale (Square d)}

theorem charge_kernel (ht : D.tr = matrixTr d) (hq : IsStarProjection Q) (hp : P*Q=Q)
    (he : errorPair t P X Y * Q = 0) : D.tr ((Y*Q)ᴴ*(Y*Q)) ≤ t^2 * D.tr Q := by
  have ha := congrArg (fun A => Q*A) he
  change Q*(errorPair t P X Y * Q) = Q*0 at ha
  rw [errorPair,Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,hp,
    Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,Free.sq hq,Matrix.mul_zero,
    sub_eq_zero] at ha
  have hb := congrArg D.tr ha
  rw [map_add] at hb
  have hx (A : Square d) : Q*(Aᴴ*A*Q) = (A*Q)ᴴ*(A*Q) := by
    rw [conjTranspose_mul,(matrix_proj.mp hq).hermitian]
    simp only [Matrix.mul_assoc]
  have hs : D.tr ((t:ℂ)^2 • Q) = t^2*D.tr Q := by
    rw [ht]
    change ((((t:ℂ)^2 • Q).trace).re/d) = t^2*(Q.trace.re/d)
    rw [trace_smul,← Complex.ofReal_pow,smul_eq_mul,Complex.re_ofReal_mul,mul_div_assoc]
  rw [hx,hx,hs] at hb
  linarith [gram_positive ht (X*Q)]

theorem overlap_charge (ht : D.tr = matrixTr d) (hp : IsStarProjection P)
    (ha : IsStarProjection A) (hb : IsStarProjection B) (hg : P*B=B)
    (hv : A*Y*B=A*B) (X : Square d) (t : ℝ) :
    D.tr (A*B) ≤ t^2*D.tr P + D.rk (errorPair t P X Y) := by
  obtain ⟨Q,hq,hB,he,hd⟩ := D.cut hb (errorPair t P X Y)
  have hs := nest hg hB
  have hk := charge_kernel ht hq hs he
  have hu := gram_left ht ha (Y*Q)
  have hj : A*(Y*Q)=A*Q := by
    rw [← Matrix.mul_assoc,← hB,← Matrix.mul_assoc,hv,Matrix.mul_assoc,hB]
  rw [hj,gram_cross D ha hq] at hu
  have h₁ := overlap_le ht ha (hq.sub_of_mul_eq_right hb hB)
  rw [Matrix.mul_sub,map_sub,map_sub] at h₁
  linarith [D.rank_right (errorPair t P X Y) B,
    mul_le_mul_of_nonneg_left (D.le hp hq hs) (sq_nonneg t)]

end BoundaryDomains.Payment
