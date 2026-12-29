import Statement.Foundations.FiniteTestRational.ElementaryValue

/-! # Division-free trace recursion for a Hermitian sign test -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {K : Type} [CommRing K]

/-- The usual trace recursion multiplied at the kth step by k factorial.
The recursion uses only integer operations on an integer input. -/
def iterateMatrix (M : Block K d d) : ℕ → Block K d d
  | 0 => 1
  | k+1 => let P := M * iterateMatrix M k
    P.trace • (1 : Block K d d) - ((k+1:ℕ) : K) • P

def traceTest (M : Block K d d) (k : ℕ) : K :=
  (M * iterateMatrix M k).trace

end BoundaryDomains.FiniteTest
