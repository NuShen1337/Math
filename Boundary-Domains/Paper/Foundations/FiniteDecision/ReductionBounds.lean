import Paper.Foundations.FiniteDecision.NumberedOrders
import Paper.Foundations.FiniteDecision.GraphMembership
import Statement.Foundations.FiniteDecision.CompilationInputs

/-! # Explicit reductions with polynomial output lengths on both sides -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem reduction_bounds :
    ∃ g : Inversion → Graph, (∀ p, Printed p (g p) ∧
      (graphCode (g p)).length ≤ bitsBound (inversionCode p).length ∧ hardScores p (g p)) ∧
    ∀ real, Run Zero (fixedFormula real) ∧
      (∀ p, yesInversion p ↔ reachesRatio real (g p)) ∧
      ∀ T, (reachesRatio real T ↔ ZeroExists (fixedFormula real T)) ∧
        (expressionCode (fixedFormula real T)).length ≤
          8 * allowance (lengthBase literalSize (graphCode T).length 22 0 0 +
            2*(graphCode T).length + 25) 13 := by
  choose g hg using print_exists
  have hp := fun p => printed_orders (hg p)
  exact ⟨g,fun p => ⟨hg p,(hp p).1,(hp p).2.1⟩,fun real =>
    ⟨(fixed_real_query real).1,fun p => ((hp p).2.2 real).symm,(fixed_real_query real).2⟩⟩

end BoundaryDomains.FiniteTest
