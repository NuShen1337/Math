import Theoretical.Foundations.FiniteDecision.TermBounds
import Theoretical.Foundations.FiniteDecision.GraphCode
import Theoretical.Foundations.FiniteTest.LengthFormula

/-! # A polynomial in the actual number of input bits -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem base_22 (T : Graph) :
    lengthBase literalSize T.n 22 0 ((T.n:ℚ)/11) ≤
      lengthBase literalSize (graphCode T).length 22 0 0 + 2*(graphCode T).length + 25 := by
  have h := ratio_width T.n
  rw [graph_length]
  unfold lengthBase
  omega

theorem printed_size (real : Bool) (T : Graph) :
    (expressionCode (fixedFormula real T)).length ≤
      8 * allowance (lengthBase literalSize (graphCode T).length 22 0 0 +
        2*(graphCode T).length + 25) 13 := by
  apply (expression_size _).trans
  apply Nat.mul_le_mul_left
  exact formula_weight real T (base_22 T) (by split <;> decide)

end BoundaryDomains.FiniteTest
