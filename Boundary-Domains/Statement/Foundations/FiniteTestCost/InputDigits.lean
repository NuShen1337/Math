import Statement.Foundations.FiniteTestCost.ValueLimits

/-! # Binary bounds for the explicit signed input and the intermediate values -/

noncomputable section
namespace BoundaryDomains.FiniteVerify

open Matrix Effective Finset FiniteTest
variable {A B : Type}
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

structure Digits (L : ℕ) (b p q : ℕ) (t : ℚ) (U : Fin n → IntBlock d) : Prop where
  vertices : n ≤ 2^L
  order : d ≤ 2^L
  denominator : b ≤ 2^L
  tolerance : p ≤ 2^L
  scale : q ≤ 2^L
  numerator : |t.num| ≤ (2:ℤ)^L
  divisor : t.den ≤ 2^L
  entries : ∀ i u v, |(U i u v).re| ≤ (2:ℤ)^L ∧ |(U i u v).im| ≤ (2:ℤ)^L

def bitBound (d L : ℕ) := (L+1) * powerLimit d

end BoundaryDomains.FiniteVerify
