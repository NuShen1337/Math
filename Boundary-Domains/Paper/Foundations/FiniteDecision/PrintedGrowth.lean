import Paper.Foundations.FiniteDecision.ReductionBounds
import Theoretical.Foundations.FiniteDecision.CurveEval

/-! # Uniform polynomial growth in the bit lengths of the input words -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem printed_growth :
    ∃ P Q : Polynomial ℕ,
      (∀ p, ∃ T, Printed p T) ∧
      (∀ p T, Printed p T →
        (graphCode T).length ≤ P.eval (inversionCode p).length ∧ hardScores p T ∧
          ∀ real, yesInversion p ↔ reachesRatio real T) ∧
      (∀ real, Run Zero (fixedFormula real) ∧ ∀ T,
        (expressionCode (fixedFormula real T)).length ≤ Q.eval (graphCode T).length ∧
        (reachesRatio real T ↔ ZeroExists (fixedFormula real T))) := by
  refine ⟨outputCurve,termCurve,print_exists,fun p T h => ?_,fun real => ?_⟩
  · obtain ⟨ha,hb,hc⟩ := printed_orders h
    rw [output_curve]
    exact ⟨ha,hb,fun real => (hc real).symm⟩
  · obtain ⟨he,ht⟩ := fixed_real_query real
    refine ⟨he,fun T => ?_⟩
    rw [term_curve]
    exact ⟨(ht T).2,(ht T).1⟩

end BoundaryDomains.FiniteTest
