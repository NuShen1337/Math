import Theoretical.Foundations.FiniteTestRational.ScalarCode

/-! # Scalar extension commutes with the integral trace recurrence -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable (M : IntBlock d)

theorem iterate_map (k : ℕ) :
    scalarMap (iterateMatrix M k) = iterateMatrix (scalarMap M) k := by
  induction k with
  | zero => rw [iterateMatrix,iterateMatrix,scalarMap_one]
  | succ k ih =>
    rw [iterateMatrix,iterateMatrix,scalarMap_sub,scalarMap_smul,scalarMap_trace,
      scalarMap_smul,scalarMap_one,scalarMap_mul,ih]
    simp only [map_natCast]

theorem trace_map_int (k : ℕ) :
    GaussianInt.toComplex (traceTest M k) = traceTest (scalarMap M) k := by
  rw [traceTest,traceTest,scalarMap_trace,scalarMap_mul,iterate_map]

end BoundaryDomains.FiniteTest
