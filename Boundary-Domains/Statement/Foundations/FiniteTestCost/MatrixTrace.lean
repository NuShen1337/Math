import Statement.Foundations.FiniteTestCost.ArithmeticTrace

/-! # Entrywise traces, dot products and matrix products -/

noncomputable section
namespace BoundaryDomains.FiniteVerify

open Matrix Effective Finset FiniteTest
variable {A B : Type}
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

def arrange (f : Fin d → Fin d → Trace GaussianInt) : Trace (IntBlock d) :=
  (wires d fun i => wires d (f i)).view Matrix.of

def verifyAll (f : Fin d → Fin d → Trace Bool) : Trace Bool :=
  each d fun i => each d (f i)

def product (M N : IntBlock d) : Trace (IntBlock d) :=
  arrange fun i j => (wires d fun k => store (M i k * N k j)).next addAll

def scaleBy (c : GaussianInt) (M : IntBlock d) : Trace (IntBlock d) :=
  arrange fun i j => store (c * M i j)

def transposeStar (M : IntBlock d) : Trace (IntBlock d) :=
  arrange fun i j => store (star (M j i))

def difference (M N : IntBlock d) : Trace (IntBlock d) :=
  arrange fun i j => store (M i j - N i j)

def sameMatrix (M N : IntBlock d) : Trace Bool :=
  verifyAll fun i j => bit (decide (M i j = N i j))

def diagonalTotal (M : IntBlock d) := addAll fun i => M i i

end BoundaryDomains.FiniteVerify
