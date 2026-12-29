import Statement.Foundations.FiniteTestCost.Counts

/-! # An explicit polynomial for the number of scalar operations -/

noncomputable section
namespace BoundaryDomains.FiniteVerify

open Matrix Effective Finset FiniteTest
variable {A B : Type}
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem count_eq (n d : ℕ) :
    verifierCount n d =
      n^2 * (2*d^5+6*d^4+6*d^3+8*d^2+3*d+5) +
      n * (2*d^3+9*d^2+7*d+10) + 9 := by
  unfold verifierCount projectionCount windowCount scoreCount residualCount coefficientsCount
    updateCount productCount matrixCount equalityCount allCount joinCount
  ring

end BoundaryDomains.FiniteVerify
