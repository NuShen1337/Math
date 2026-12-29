import Theoretical.Foundations.FiniteTestSteps.GaussianPair

/-! # Gaussian multiplication on codes -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {f g : A → GaussianInt} {n : A → ℕ}

theorem integer_mul (hf : Run Zero f) (hg : Run Zero g) :
    Run Zero (fun a => f a * g a) := by
  have hr := reQ_run.comp hf
  have hi := imQ_run.comp hf
  have hs := reQ_run.comp hg
  have ht := imQ_run.comp hg
  apply integer_run
  · refine ((hr.qmul hs).qsub (hi.qmul ht)).ext ?_
    intro a
    simp only [reQ,imQ,Zsqrtd.re_mul]
    push_cast
    ring
  · refine ((hr.qmul ht).qadd (hi.qmul hs)).ext ?_
    intro a
    simp [reQ,imQ]

end BoundaryDomains.FiniteTest
