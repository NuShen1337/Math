import Statement.Foundations.FiniteTestCost.ArithmeticTrace

/-! # Explicit operation-count polynomials -/

noncomputable section
namespace BoundaryDomains.FiniteVerify

open Matrix Effective Finset FiniteTest
variable {A B : Type}
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

def allCount (n c : ℕ) := n*c + (n+1)

def joinCount (a b : ℕ) := a+(b+1)

def matrixCount (d : ℕ) := d*(d*1)

def productCount (d : ℕ) := d*(d*(d*1+(d+1)))

def equalityCount (d : ℕ) := allCount d (allCount d 1)

def updateCount (d : ℕ) :=
  productCount d + ((d+1) + (matrixCount d + (matrixCount d + matrixCount d)))

def coefficientsCount (d : ℕ) :=
  allCount d (d * updateCount d + (productCount d + ((d+1)+1)))

def residualCount (d : ℕ) :=
  1 + (matrixCount d + (matrixCount d +
    (productCount d + (matrixCount d + coefficientsCount d))))

def projectionCount (d : ℕ) :=
  matrixCount d + (productCount d + (matrixCount d +
    joinCount (equalityCount d) (joinCount (equalityCount d) (equalityCount d))))

def windowCount (d : ℕ) :=
  productCount d + (matrixCount d + (1+(1+residualCount d)))

def scoreCount (n d : ℕ) :=
  n*(d+1) + ((n+1)+(1+(1+(1+1))))

def verifierCount (n d : ℕ) :=
  joinCount (allCount n (projectionCount d))
    (joinCount (allCount n (allCount n (windowCount d))) (scoreCount n d))

end BoundaryDomains.FiniteVerify
