import Theoretical.Foundations.FiniteTestRational.ScalarCode
import Theoretical.Foundations.FiniteTest.GapFactor

/-! # The operator test as a Hermitian matrix inequality -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (P : IntBlock d) (n : ℕ)

theorem scalar_residual :
    scalarMap (residual P n) =
      algebraMap ℝ (Square d) (n^2) - (scalarMap P)ᴴ * scalarMap P := by
  rw [residual,scalarMap_sub,scalarMap_mul,scalarMap_star,scalarMap_smul,scalarMap_one,
    Algebra.algebraMap_eq_smul_one]
  simp only [map_pow,map_natCast]
  ext i j
  simp [Matrix.smul_apply,Complex.real_smul]

theorem residual_hermitian : (scalarMap (residual P n)).IsHermitian := by
  rw [scalar_residual]
  exact (IsHermitian.sub (by simp [Matrix.IsHermitian,Algebra.algebraMap_eq_smul_one])
    (isHermitian_conjTranspose_mul_self _))

theorem residual_iff :
    (scalarMap (residual P n)).PosSemidef ↔ ‖scalarMap P‖ ≤ (n:ℝ) := by
  have ht := CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg (n:ℝ))
    (posSemidef_conjTranspose_mul_self (scalarMap P)).nonneg
  rw [l2_opNorm_conjTranspose_mul_self] at ht
  rw [scalar_residual,← Matrix.nonneg_iff_posSemidef,sub_nonneg,← ht,← sq,
    sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg n)]

end BoundaryDomains.FiniteTest
