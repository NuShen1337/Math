import Statement.Inverse.SoftReward.SoftPayData
import Theoretical.Inverse.MatrixDimension.MatrixModel
import Theoretical.Foundations.Costs.Penalty

/-! # The trace of a product of two projections and monotonicity under compression -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : Game n q}

variable {D : Scale (Square d)}

theorem gram_positive (ht : D.tr = matrixTr d) (A : Square d) :
    0 ≤ D.tr (Aᴴ*A) := by
  rw [ht]
  change 0 ≤ (Aᴴ*A).trace.re / d
  have he := badCount_trace A 0
  exact div_nonneg (by simpa using he) (by positivity)

theorem gram_cross (D : Scale (Square d)) (hp : IsStarProjection P)
    (hq : IsStarProjection Q) : D.tr ((P*Q)ᴴ*(P*Q)) = D.tr (P*Q) := by
  rw [conjTranspose_mul,(matrix_proj.mp hp).hermitian,(matrix_proj.mp hq).hermitian,
    Matrix.mul_assoc,← Matrix.mul_assoc P,Free.sq hp,D.cyclic,Matrix.mul_assoc,Free.sq hq]

theorem gram_left (ht : D.tr = matrixTr d) (hp : IsStarProjection P)
    (A : Square d) : D.tr ((P*A)ᴴ*(P*A)) ≤ D.tr (Aᴴ*A) := by
  have hs (B : Square d) (h : IsStarProjection B) :
      (B*A)ᴴ*(B*A) = Aᴴ*(B*A) := by
    rw [conjTranspose_mul,(matrix_proj.mp h).hermitian,
      Matrix.mul_assoc,← Matrix.mul_assoc B,Free.sq h]
  have he := gram_positive ht ((1-P)*A)
  rw [hs _ hp.one_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,map_sub] at he
  rw [hs _ hp]
  exact sub_nonneg.mp he

theorem overlap_le (ht : D.tr = matrixTr d) (hp : IsStarProjection P)
    (hq : IsStarProjection Q) : D.tr (P*Q) ≤ D.tr Q := by
  rw [← gram_cross D hp hq]
  refine (gram_left ht hp Q).trans_eq ?_
  rw [(matrix_proj.mp hq).hermitian,Free.sq hq]

end BoundaryDomains.Payment
