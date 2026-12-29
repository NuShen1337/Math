import Statement.Foundations.FiniteTestRational.RatTableData
import Theoretical.Foundations.FiniteTestRational.ScalarCode

/-! # Adjoints at a common positive denominator -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {b : ℕ} (U : IntBlock d)

theorem scalar_unpack (hb : 0 < b) : scalarMap U = (b:ℂ) • unpack b U := by
  rw [unpack,smul_smul,mul_inv_cancel₀ (by positivity : (b:ℂ) ≠ 0),one_smul]

theorem integer_hermitian (hb : 0 < b) :
    Uᴴ = U ↔ (unpack b U)ᴴ = unpack b U := by
  rw [← scalarMap_injective.eq_iff,scalarMap_star,scalar_unpack U hb,conjTranspose_smul,
    star_natCast]
  exact (smul_right_injective (Square d) (by positivity : (b:ℂ) ≠ 0)).eq_iff

end BoundaryDomains.FiniteTest
