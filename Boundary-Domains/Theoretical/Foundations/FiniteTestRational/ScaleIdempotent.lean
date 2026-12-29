import Theoretical.Foundations.FiniteTestRational.ScaleHermitian

/-! # Scaled idempotency on numerator matrices -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem integer_idem {b : ℕ} (U : IntBlock d) (hb : 0 < b) :
    U*U = (b:GaussianInt) • U ↔ unpack b U * unpack b U = unpack b U := by
  rw [← scalarMap_injective.eq_iff,scalarMap_mul,scalarMap_smul,map_natCast,
    scalar_unpack U hb,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_smul]
  exact (smul_right_injective (Square d) (by positivity : (b:ℂ)*b ≠ 0)).eq_iff

end BoundaryDomains.FiniteTest
