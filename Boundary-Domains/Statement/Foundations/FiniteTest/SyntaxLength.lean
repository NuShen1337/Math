import Statement.Foundations.FiniteTest.TableTests

/-! # Polynomial bounds with a separate cost for each rational literal -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

/-- Labels are charged in unary. Rational constants are charged at their supplied
encoding lengths. The bounds apply to the entire tree, even with no shared subterms. -/
def Term.weight (w : ℚ → ℕ) : Term → ℕ
  | .coord (k,a,b,i,j,c) => 1+k+a+b+i+j+c
  | .const q => w q + 1
  | .plus a b | .times a b => a.weight w + b.weight w + 1

def lengthBase (w : ℚ → ℕ) (n D : ℕ) (z t : ℚ) :=
  10 + 2*n + 2*D + w 0 + w 1 + w (-1) + w z + w t

def allowance (s i : ℕ) := (s+1) * (64 * (s+1))^i

def PartBound (w : ℚ → ℕ) (s i : ℕ) (a : Parts) : Prop :=
  a.1.weight w ≤ allowance s i ∧ a.2.weight w ≤ allowance s i

def MatrixBound (w : ℚ → ℕ) (s i d : ℕ) (A : ArrayExpr) : Prop :=
  ∀ a < d, ∀ b < d, PartBound w s i (A a b)

end BoundaryDomains.FiniteTest
