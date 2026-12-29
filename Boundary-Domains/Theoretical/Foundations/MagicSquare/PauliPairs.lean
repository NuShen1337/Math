import Statement.Foundations.MagicSquare.MagicMatrices

/-! # Products of two spin matrices and their tensor products -/

noncomputable section
namespace BoundaryDomains.Magic

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix
open scoped Matrix Matrix.Norms.L2Operator
open scoped Kronecker

theorem pauli_star : Xᴴ = X ∧ Yᴴ = Y ∧ Zᴴ = Z := by
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [X,Y,Z,Matrix.conjTranspose_apply]

theorem pauli_squares : X * X = 1 ∧ Y * Y = 1 ∧ Z * Z = 1 := by
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [X,Y,Z,Matrix.mul_apply,Fin.sum_univ_two,Complex.I_mul_I]

theorem xz : X * Z = (-Complex.I) • Y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [X,Y,Z,Matrix.mul_apply,Fin.sum_univ_two,Complex.I_mul_I]

theorem zx : Z * X = Complex.I • Y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [X,Y,Z,Matrix.mul_apply,Fin.sum_univ_two,Complex.I_mul_I]

theorem tensor_star (A B : Square 2) : (tensor A B)ᴴ = tensor Aᴴ Bᴴ := by
  change (reindex qubits qubits (A ⊗ₖ B))ᴴ = reindex qubits qubits (Aᴴ ⊗ₖ Bᴴ)
  rw [conjTranspose_reindex,conjTranspose_kronecker]

theorem tensor_one : tensor 1 1 = 1 := by
  unfold tensor
  rw [one_kronecker_one,map_one]

theorem tensor_mul (A B C D : Square 2) :
    tensor A B * tensor C D = tensor (A*C) (B*D) := by
  unfold tensor
  rw [← map_mul, ← mul_kronecker_mul]

theorem tensor_scale (r s : ℂ) (A B : Square 2) :
    tensor (r • A) (s • B) = (r*s) • tensor A B := by
  unfold tensor
  rw [smul_kronecker,kronecker_smul,smul_smul,map_smul]

theorem two_crossings : tensor X Z * tensor Z X = tensor Y Y := by
  rw [tensor_mul,xz,zx,tensor_scale,neg_mul,Complex.I_mul_I,neg_neg,one_smul]

theorem last_crossing : tensor X X * tensor Z Z = -tensor Y Y := by
  rw [tensor_mul,xz,tensor_scale,neg_mul_neg,Complex.I_mul_I,neg_one_smul]

end BoundaryDomains.Magic
