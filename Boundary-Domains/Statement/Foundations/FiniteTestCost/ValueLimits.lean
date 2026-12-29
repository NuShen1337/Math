import Statement.Foundations.FiniteTestCost.ArithmeticTrace

/-! # Bounding the supplied coordinates and exact rational scalars -/

noncomputable section
namespace BoundaryDomains.FiniteVerify

open Matrix Effective Finset FiniteTest
variable {A B : Type}
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

structure Height (r : ℝ) (b p q : ℕ) (t : ℚ) (U : Fin n → IntBlock d) : Prop where
  base : 2 ≤ r
  vertices : (n:ℝ) ≤ r
  order : (d:ℝ) ≤ r
  denominator : (b:ℝ) ≤ r
  tolerance : (p:ℝ) ≤ r
  scale : (q:ℝ) ≤ r
  numerator : |(t.num:ℝ)| ≤ r
  divisor : (t.den:ℝ) ≤ r
  entries : ∀ i, Small (U i) r

def powerLimit (d : ℕ) := (d+1)*13

end BoundaryDomains.FiniteVerify
