import Statement.Foundations.Experiments.Definitions

/-! # Scalar traces on the finite spectrum of the absolute value -/

noncomputable section
namespace BoundaryDomains.Program

open Finset Filter Topology Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {V : Type*} {d k m n : ℕ} {F : Coeff}
variable {A : Square d} {B : Square m} {Y : Square n}

def singularTotal (A : Square d) (f : ℝ → ℝ) : ℝ :=
  ∑ i, f (Real.sqrt (squaredValues A i))

def aboveAt (t x : ℝ) : ℝ := if t < x then 1 else 0

end BoundaryDomains.Program
