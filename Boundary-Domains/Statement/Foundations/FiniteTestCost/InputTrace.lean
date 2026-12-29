import Statement.Foundations.FiniteTestCost.PowerTrace

/-! # The full verifier on integral numerator arrays -/

noncomputable section
namespace BoundaryDomains.FiniteVerify

open Matrix Effective Finset FiniteTest
variable {A B : Type}
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

def vertex (real : Bool) (b : ℕ) (M : IntBlock d) : Trace Bool :=
  (transposeStar M).next fun N =>
    (product M M).next fun P =>
      (scaleBy (b:GaussianInt) M).next fun Q =>
        both (sameMatrix N M) (both (sameMatrix P Q)
          (verifyAll fun i j => bit (decide (real = true → (M i j).im = 0))))

def edge (b p q : ℕ) (M N : IntBlock d) : Trace Bool :=
  (product M N).next fun P =>
    (scaleBy (q:GaussianInt) P).next fun Q =>
      (store ((p:GaussianInt)*b)).next fun l =>
        (store (l*b)).next (normGate Q)

def total (b : ℕ) (t : ℚ) (U : Fin n → IntBlock d) : Trace Bool :=
  (wires n fun v => diagonalTotal (U v)).next fun a =>
    (addAll a).next fun z =>
      (store ((t.num:GaussianInt) * d)).next fun l =>
        (store (l*b)).next fun l' =>
          (store ((t.den:GaussianInt)*z)).next fun r => bit (decide (l'.re ≤ r.re))

def verify (real : Bool) (E : Fin n → Fin n → Prop) (b p q : ℕ) (t : ℚ)
    (U : Fin n → IntBlock d) : Trace Bool :=
  both (each n fun v => vertex real b (U v))
    (both (verifyAll fun i j => if E i j then edge b p q (U i) (U j) else bit true)
      (total b t U))

end BoundaryDomains.FiniteVerify
