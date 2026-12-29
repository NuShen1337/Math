import Statement.Foundations.FiniteDecision.GrowthCurves

/-! # Evaluation of the actual word-length polynomials -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

open Polynomial

theorem row_curve (m : ℕ) : rowCurve.eval m = costBound m m := by
  simp only [rowCurve,eval_add,eval_X,eval_C,eval_mul,costBound]

theorem graph_curve (m : ℕ) : graphCurve.eval m = vertexBound m := by
  simp only [graphCurve,eval_add,eval_X,eval_C,eval_mul,row_curve,vertexBound,quotaBound]

theorem output_curve (m : ℕ) : outputCurve.eval m = bitsBound m := by
  simp only [outputCurve,eval_add,eval_mul,eval_C,graph_curve,bitsBound]

theorem length_curve (m : ℕ) :
    lengthCurve.eval m = lengthBase literalSize m 22 0 0 + 2*m + 25 := by
  simp only [lengthCurve,lengthBase,eval_add,eval_mul,eval_C,eval_X]

theorem term_curve (m : ℕ) :
    termCurve.eval m = 8 * allowance (lengthBase literalSize m 22 0 0 + 2*m + 25) 13 := by
  simp only [termCurve,allowance,eval_add,eval_mul,eval_pow,eval_C,length_curve]

end BoundaryDomains.FiniteTest
