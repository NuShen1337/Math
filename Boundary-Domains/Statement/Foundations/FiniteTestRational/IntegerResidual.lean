import Statement.Foundations.FiniteTestRational.Faddeev
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-! # The scaled Hermitian residual with Gaussian integer coefficients -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

abbrev IntBlock (d : ℕ) := Block GaussianInt d d

def scalarMap (M : IntBlock d) := M.map GaussianInt.toComplex

def residual (P : IntBlock d) (n : ℕ) :=
  (n:GaussianInt)^2 • (1 : IntBlock d) - Pᴴ * P

def integerTest (P : IntBlock d) (n : ℕ) : Prop :=
  ∀ k < d, 0 ≤ (traceTest (residual P n) k).re

end BoundaryDomains.FiniteTest
