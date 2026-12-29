import Theoretical.Foundations.FiniteTestSteps.GaussianObservation

/-! # Exact equalities and comparisons with zero -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {f g : A → GaussianInt} {n : A → ℕ}

theorem integer_compare (hf : Run Zero f) (hg : Run Zero g) :
    Computes Zero (fun a => f a = g a) :=
  (((reQ_run.comp hf).qeq (reQ_run.comp hg)).and
    ((imQ_run.comp hf).qeq (imQ_run.comp hg))).ext fun _ => integer_eq _ _

theorem integer_nonneg (hf : Run Zero f) :
    Computes Zero (fun a => 0 ≤ (f a).re) :=
  ((Run.const 0).qle (reQ_run.comp hf)).ext fun _ => by simp [reQ]

theorem integer_real (hf : Run Zero f) :
    Computes Zero (fun a => (f a).im = 0) :=
  ((imQ_run.comp hf).qeq (Run.const 0)).ext fun _ => by simp [imQ]

end BoundaryDomains.FiniteTest
