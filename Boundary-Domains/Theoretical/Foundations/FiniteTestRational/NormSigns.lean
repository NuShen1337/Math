import Theoretical.Foundations.FiniteTestRational.ScaleHermitian
import Theoretical.Foundations.FiniteTestRational.IntegerCriterion

/-! # Positive and zero windows with the same integer test -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem integral_edge {b p q : ℕ} (U V : IntBlock d) (hb : 0 < b) (hq : 0 < q) :
    integerTest ((q:GaussianInt) • (U * V)) (p*b*b) ↔
      ‖unpack b U * unpack b V‖ ≤ (p:ℝ)/q := by
  rw [integer_criterion,scalarMap_smul,map_natCast,scalarMap_mul,
    scalar_unpack U hb,scalar_unpack V hb,Matrix.smul_mul,Matrix.mul_smul,
    norm_smul,norm_smul,norm_smul,Complex.norm_natCast,Complex.norm_natCast,
    le_div_iff₀ (by positivity : 0 < (q:ℝ))]
  push_cast
  conv_rhs => rw [← mul_le_mul_iff_left₀ (show 0 < (b:ℝ)*b by positivity)]
  ring_nf

end BoundaryDomains.FiniteTest
