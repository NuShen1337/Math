import Theoretical.Foundations.Coefficients.Realification
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # An intertwining column for the doubled real block matrix -/

noncomputable section
namespace BoundaryDomains.OrderAudit

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d : ℕ} {V : Type*} {P Q : Square d}

open RealBlocks

theorem column_frame (A : Square d) :
    ∃ B : Matrix (Fin d ⊕ Fin d) (Fin d) ℂ, Bᴴ*B = (2:ℂ) • (1:Square d) ∧
      doubled A * B = B*A := by
  let B := fromRows (1:Square d) ((-Complex.I) • (1:Square d))
  refine ⟨B,?_,?_⟩
  · unfold B
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows,
      conjTranspose_one,conjTranspose_smul,conjTranspose_one,Matrix.mul_one,
      Matrix.smul_mul,Matrix.one_mul,smul_smul]
    simp [two_smul]
  unfold B doubled
  rw [fromBlocks_mul_fromRows,fromRows_mul,Matrix.mul_one,Matrix.mul_smul,
    Matrix.mul_one,Matrix.mul_one,Matrix.mul_smul,Matrix.mul_one,Matrix.one_mul,
    Matrix.smul_mul,Matrix.one_mul]
  ext (i|i) j <;> apply Complex.ext <;>
    simp [rePart,imPart,Complex.mul_re,Complex.mul_im]

theorem intertwines_realify (A : Square d) :
    ∃ R : Block ℂ (d+d) d, Rᴴ*R = (2:ℂ) • (1:Square d) ∧ realify A * R = R*A := by
  obtain ⟨B,hb,he⟩ := column_frame A
  let e : Fin d ⊕ Fin d ≃ Fin (d+d) := finSumFinEquiv
  let i := Equiv.refl (Fin d)
  refine ⟨reindex e i B,?_,?_⟩
  · rw [conjTranspose_reindex]
    exact (submatrix_mul_equiv Bᴴ B i.symm e.symm i.symm).trans (by rw [hb]; rfl)
  change reindex e e (doubled A) * reindex e i B = reindex e i B * A
  refine (submatrix_mul_equiv (doubled A) B e.symm e.symm i.symm).trans ?_
  rw [he]
  exact (submatrix_mul_equiv B A e.symm i.symm i.symm).symm

end BoundaryDomains.OrderAudit
