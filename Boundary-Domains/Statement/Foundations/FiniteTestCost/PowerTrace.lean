import Statement.Foundations.FiniteTestCost.MatrixTrace

/-! # Factorial-scaled trace tests with explicit matrix reuse -/

noncomputable section
namespace BoundaryDomains.FiniteVerify

open Matrix Effective Finset FiniteTest
variable {A B : Type}
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

def step (M : IntBlock d) (k : ℕ) (D : IntBlock d) : Trace (IntBlock d) :=
  (product M D).next fun Y =>
    (diagonalTotal Y).next fun c =>
      (scaleBy c (1 : IntBlock d)).next fun L =>
        (scaleBy ((k+1:ℕ) : GaussianInt) Y).next fun R => difference L R

def stages (M : IntBlock d) : ℕ → Trace (IntBlock d)
  | 0 => ⟨1,0,∅⟩
  | k+1 => (stages M k).next (step M k)

def coefficients (M : IntBlock d) : Trace Bool :=
  each d fun i =>
    (stages M i.val).next fun D =>
      (product M D).next fun Y =>
        (diagonalTotal Y).next fun c => bit (decide (0 ≤ c.re))

def normGate (M : IntBlock d) (n : GaussianInt) : Trace Bool :=
  (store (n*n)).next fun r =>
    (scaleBy r (1 : IntBlock d)).next fun L =>
      (transposeStar M).next fun N =>
        (product N M).next fun R =>
          (difference L R).next coefficients

end BoundaryDomains.FiniteVerify
