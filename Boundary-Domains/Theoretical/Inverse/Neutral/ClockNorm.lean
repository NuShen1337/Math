import Theoretical.Inverse.Neutral.ClockForm

/-! # A bound for the full error from its four tests -/

noncomputable section
namespace BoundaryDomains.Clock

open Matrix Finset Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n p q N : ℕ} {F : Coeff} {t : ℝ} {A B C D : Square d}

theorem exchange_unitary :
    quad (0 : Square d) 1 1 0 ∈ unitary (Square (d+d)) := by
  have h : star (quad (0 : Square d) 1 1 0) * quad 0 1 1 0 = 1 := by
    rw [quad_star,quad_product]
    simp only [conjTranspose_one,conjTranspose_zero,Matrix.zero_mul,Matrix.one_mul,
      add_zero,zero_add,quad_one]
  exact ⟨h,mul_eq_one_comm.mp h⟩

theorem diag_anti :
    quad A B C D = diagonalPair (A,D) + quad 0 1 1 0 * diagonalPair (C,B) := by
  rw [quad_pair,quad_pair,quad_product]
  simp only [Matrix.zero_mul,Matrix.one_mul,add_zero,zero_add]
  ext i j
  simp only [quad,reindex_apply,Matrix.add_apply,submatrix_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp

theorem quad_norm (ha : ‖A‖ ≤ t) (hb : ‖B‖ ≤ t) (hc : ‖C‖ ≤ t) (hd : ‖D‖ ≤ t) :
    ‖quad A B C D‖ ≤ 2*t := by
  have h := (NonUnitalStarAlgHom.norm_apply_le diagonalPair (A,D)).trans (max_le ha hd)
  have k := (NonUnitalStarAlgHom.norm_apply_le diagonalPair (C,B)).trans (max_le hc hb)
  rw [diag_anti,two_mul]
  refine (norm_add_le _ _).trans (add_le_add h ?_)
  exact (CStarRing.norm_coe_unitary_mul (⟨_,exchange_unitary⟩ :
    unitary (Square (d+d))) (diagonalPair (C,B))).le.trans k

end BoundaryDomains.Clock
