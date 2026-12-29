import Statement.Foundations.FiniteTestRational.RationalOrder

/-! # Decisions on explicit integral data -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

/-- Graph, physical order, numerator and denominator of the window, and target. -/
abbrev TestData := Graph × ℕ × ℕ × ℕ × ℚ

/-- Denominator and two arrays in base 2b+1. -/
abbrev Container := ℕ × ℕ × ℕ

def inspect (real : Bool) (x : TestData × Container) : Prop :=
  verified real x.1.1.G.Adj x.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2
    (arrayAt x.1.1.n x.1.2.1 x.2.1 x.2.2.1 x.2.2.2)

def available (real : Bool) (x : TestData × ℕ) : Prop :=
  0 < x.2 ∧ ∃ r < arrayLimit x.1.1.n x.1.2.1 x.2,
    ∃ s < arrayLimit x.1.1.n x.1.2.1 x.2, inspect real (x.1,x.2,r,s)

end BoundaryDomains.FiniteTest
