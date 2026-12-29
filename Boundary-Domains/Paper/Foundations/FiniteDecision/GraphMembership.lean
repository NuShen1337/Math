import Theoretical.Foundations.FiniteDecision.ProgramSize
import Paper.Foundations.FiniteTest.PolynomialLength

/-! # An explicit polynomially bounded map into real feasibility -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem fixed_real_query (real : Bool) :
    Run Zero (fixedFormula real) ∧
    ∀ T, (reachesRatio real T ↔ ZeroExists (fixedFormula real T)) ∧
      (expressionCode (fixedFormula real T)).length ≤
        8 * allowance (lengthBase literalSize (graphCode T).length 22 0 0 +
          2*(graphCode T).length + 25) 13 := by
  refine ⟨emit_formula real (Run.id (A := Graph)) (Run.const _) (Run.const _)
      (Run.id.order.toRat.qdiv (Run.const 11)),fun T => ⟨?_,printed_size real T⟩⟩
  have hd : 0 < (if real then 22 else 11 : ℕ) := by split <;> decide
  simpa [fixedFormula,reachesRatio] using
    (formula_iff real T hd (le_refl (0:ℚ)) ((T.n:ℚ)/11)).symm

end BoundaryDomains.FiniteTest
