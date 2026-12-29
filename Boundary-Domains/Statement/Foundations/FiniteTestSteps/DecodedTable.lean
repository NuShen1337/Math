import Statement.Foundations.FiniteTestRational.ArrayCheck
import Statement.Foundations.FiniteTestSteps.IntegerBlockCode

/-! # Supplied numerator entries and nonnegative rational windows -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

abbrev Supplied := TestData × Container

def numerator (x : Supplied) (v : ℕ) : IntBlock x.1.2.1 :=
  Matrix.of fun i j => offsetValue x.2.1 x.2.2.1 x.2.2.2 (cell x.1.2.1 v i j)

def fromNumbers (x : TestData) : Query :=
  (x.1,x.2.1,(x.2.2.1:ℚ)/x.2.2.2.1,x.2.2.2.2)

def exactInput (real : Bool) (x : Query) : Prop :=
  0 ≤ x.2.2.1 ∧ Reaches (subfield real) x.1.G.Adj x.2.2.1 x.2.2.2 x.2.1

def boundedInput (real : Bool) (x : TestData × ℕ) : Prop :=
  0 < x.1.2.2.2.1 ∧
    cappedWitness real x.1.1.G.Adj x.1.2.1 x.2 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2

end BoundaryDomains.FiniteTest
