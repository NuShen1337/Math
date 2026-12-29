import Statement.Inverse.ScalarExtension.FieldClifford
import Theoretical.Inverse.Forms.RepeatMap
import Theoretical.Foundations.Coefficients.EntryAlgebra

/-! # Tensor arithmetic with the library convention for repeated coordinates -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix Polynomial Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder ComplexConjugate Classical

variable {F : Coeff} {d k m n : ℕ} {A B C M N T U V : Square d}

open scoped Kronecker

variable {G H : Square k}

theorem tensor_mul (A B : Square d) (G H : Square k) :
    tensor A G * tensor B H = tensor (A*B) (G*H) := by
  simp only [tensor,reindex_apply,submatrix_mul_equiv,mul_kronecker_mul]

theorem tensor_star (A : Square d) (G : Square k) :
    (tensor A G)ᴴ = tensor Aᴴ Gᴴ := by
  rw [tensor,conjTranspose_reindex,conjTranspose_kronecker]
  rfl

theorem tensor_neg (A : Square d) (G : Square k) : tensor A (-G) = -tensor A G := by
  ext i j
  simp [tensor]

theorem neg_tensor (A : Square d) (G : Square k) : tensor (-A) G = -tensor A G := by
  ext i j
  simp [tensor]

theorem tensor_repeat (A : Square d) (k : ℕ) :
    tensor A (1 : Square k) = repeatMap k A := by
  ext i j
  obtain ⟨⟨i,s⟩,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j,t⟩,rfl⟩ := finProdFinEquiv.surjective j
  rw [repeat_entry]
  simp [tensor,one_apply]

theorem tensor_identity (d k : ℕ) : tensor (1 : Square d) (1 : Square k) = 1 := by
  rw [tensor_repeat,repeat_one]

theorem tensor_entries (ha : Entries F A) (hg : Entries F G) :
    Entries F (tensor A G) := by
  intro i j
  simp only [tensor,reindex_apply,submatrix_apply,kroneckerMap_apply]
  exact Coeff.mul (ha _ _) (hg _ _)

end BoundaryDomains.Factor
