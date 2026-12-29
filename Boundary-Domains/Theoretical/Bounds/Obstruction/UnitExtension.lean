import Theoretical.Bounds.Obstruction.SharpMatrix

/-! # Appending the last coordinates of a realization -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder ComplexConjugate

variable {F : Coeff} {d k m n r : ℕ} {x y z t : ℂ} {a b c : ℚ}
  {A P Q : Square d} {U W Y : Block ℂ d 1}

theorem extend_identity {D : Block ℂ n 1} (hd : Entries F D)
    (hu : Entries F U) (hg : Uᴴ*U = x • (1 : Square 1)) :
    n+d ∈ sizes F (lastGram D x) := by
  let X := fromBlocks (1 : Square n) D (0 : Block ℂ d n) U
  refine ⟨X.submatrix finSumFinEquiv.symm id,?_,?_⟩
  · intro i j
    rw [submatrix_apply]
    cases finSumFinEquiv.symm i <;> cases j
    · exact admits_one_matrix F _ _
    · exact hd _ _
    · exact F.zero
    · exact hu _ _
  rw [conjTranspose_submatrix,submatrix_mul_equiv,submatrix_id_id]
  unfold X
  rw [fromBlocks_conjTranspose,fromBlocks_multiply,conjTranspose_one,conjTranspose_zero,
    Matrix.one_mul,Matrix.one_mul,Matrix.mul_one,Matrix.zero_mul,Matrix.zero_mul,
    Matrix.mul_zero,add_zero,add_zero,add_zero,hg]
  rfl

theorem scalar_field (F : Coeff) (n : ℕ) : Entries F (scalarUnit n) := by
  have h : F.admits ((3:ℂ)/4) := by
    simpa using F.rational_scalar (3/4)
  exact fun _ _ => Coeff.mul h (admits_one_matrix F _ _)

theorem scalar_gram (n : ℕ) :
    (scalarUnit n)ᴴ*scalarUnit n+((7:ℂ)/16) • (1 : Square 1) = 1 := by
  ext i j
  fin_cases i; fin_cases j
  norm_num [scalarUnit,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]

end BoundaryDomains.Bounds.Bag
