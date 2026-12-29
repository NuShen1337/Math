import Statement.Foundations.FiniteTest.OrderQuery
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! # Factoring the operator window by an unrestricted complex Gram matrix -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

open scoped MatrixOrder

theorem factor_norm (A : Square d) (hz : 0 ≤ z) :
    ‖A‖ ≤ z ↔ ∃ L : Square d, Aᴴ*A + Lᴴ*L = algebraMap ℝ (Square d) (z^2) := by
  have ht := CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg z)
    (posSemidef_conjTranspose_mul_self A).nonneg
  rw [l2_opNorm_conjTranspose_mul_self] at ht
  rw [← sq_le_sq₀ (norm_nonneg A) hz,pow_two ‖A‖,ht,← sub_nonneg,
    CStarAlgebra.nonneg_iff_eq_star_mul_self]
  exact exists_congr (fun L => by rw [sub_eq_iff_eq_add,star_eq_conjTranspose,add_comm _ (Aᴴ*A),eq_comm])

end BoundaryDomains.FiniteTest
