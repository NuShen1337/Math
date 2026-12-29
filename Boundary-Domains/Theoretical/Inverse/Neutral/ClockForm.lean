import Statement.Inverse.Neutral.NeutralData
import Theoretical.Inverse.Orders.BlockPrograms

/-! # Block multiplication in the interleaved clock -/

noncomputable section
namespace BoundaryDomains.Clock

open Matrix Finset Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n p q N : ℕ} {F : Coeff} {t : ℝ} {A B C D : Square d}

variable {E G U V : Square d}

theorem quad_product :
    quad A B C D * quad E G U V =
      quad (A*E+B*U) (A*G+B*V) (C*E+D*U) (C*G+D*V) := by
  simp only [quad,reindex_apply,submatrix_mul_equiv,fromBlocks_multiply]

theorem quad_star : star (quad A B C D) = quad Aᴴ Cᴴ Bᴴ Dᴴ := by
  simp only [quad,star_eq_conjTranspose,conjTranspose_reindex,fromBlocks_conjTranspose]

theorem quad_sub :
    quad A B C D - quad E G U V = quad (A-E) (B-G) (C-U) (D-V) := by
  ext i j
  simp only [quad,reindex_apply,Matrix.sub_apply,submatrix_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> rfl

theorem quad_pair : diagonalPair (A,B) = quad A 0 0 B := by rfl

theorem quad_one : quad (1 : Square d) 0 0 1 = 1 := by
  exact pair_one d d

theorem pair_unitary (hA : A ∈ unitary (Square d)) (hB : B ∈ unitary (Square d)) :
    diagonalPair (A,B) ∈ unitary (Square (d+d)) := by
  rw [Unitary.mem_iff,← map_star,← map_mul,← map_mul]
  change diagonalPair (star A*A,star B*B) = 1 ∧ diagonalPair (A*star A,B*star B) = 1
  rw [hA.1,hB.1,hA.2,hB.2,pair_one]
  exact ⟨rfl,rfl⟩

end BoundaryDomains.Clock
