import Theoretical.Inverse.MatrixDimension.MatrixModel
import Theoretical.Inverse.Forms.CommonGram
import Theoretical.Foundations.Coefficients.EntryAlgebra

/-! # Changing coordinates from a corner to a standard matrix algebra -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : SimpleGraph (Fin n)} {e : Finset (Fin n × Fin n)} {D : Scale (Square d)}

theorem compress_entries {U : Block ℂ d m} (ha : Entries F A) (hu : Entries F U) :
    Entries F (Uᴴ*A*U) :=
  (hu.star.mul ha).mul hu

theorem compress_adj {U : Block ℂ d m} (hp : IsProjection P) :
    (Uᴴ*P*U)ᴴ = Uᴴ*P*U := by
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hp.hermitian,
    Matrix.mul_assoc]

theorem compress_mul {U : Block ℂ d m} (ha : U*Uᴴ*A=A) (B : Square d) :
    Uᴴ*B*U*(Uᴴ*A*U) = Uᴴ*(B*A)*U := by
  rw [Matrix.mul_assoc,← Matrix.mul_assoc U,← Matrix.mul_assoc U,ha]
  simp only [Matrix.mul_assoc]

theorem compress_rank {U : Block ℂ d m} (ha : U*Uᴴ*A=A) (hp : IsProjection A) :
    A.rank ≤ (Uᴴ*A*U).rank := by
  have he : U*(Uᴴ*A*U)*Uᴴ=A := by
    have hv := congrArg Matrix.conjTranspose ha
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hp.hermitian] at hv
    rw [← Matrix.mul_assoc U,← Matrix.mul_assoc U,ha,Matrix.mul_assoc,hv]
  exact (congrArg Matrix.rank he.symm).le.trans
    ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))

end BoundaryDomains.Payment
