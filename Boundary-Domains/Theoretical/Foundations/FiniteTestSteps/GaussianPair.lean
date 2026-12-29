import Theoretical.Foundations.FiniteTestSteps.GaussianObservation
import Theoretical.Foundations.Oracle.OracleSearch

/-! # Simple operations on the two coordinates -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {f g : A → GaussianInt} {n : A → ℕ}

theorem integer_nat (hn : Run Zero n) : Run Zero (fun a => (n a:GaussianInt)) := by
  apply integer_run
  · exact hn.toRat.ext fun a => by simp [reQ]
  · exact (Run.const 0).ext fun a => by simp [imQ]

theorem integer_star (hf : Run Zero f) : Run Zero (fun a => star (f a)) := by
  apply integer_run
  · exact (reQ_run.comp hf).ext fun _ => by simp [reQ]
  · exact (imQ_run.comp hf).qneg.ext fun _ => by simp [imQ]

theorem integer_add (hf : Run Zero f) (hg : Run Zero g) :
    Run Zero (fun a => f a + g a) := by
  apply integer_run
  · exact ((reQ_run.comp hf).qadd (reQ_run.comp hg)).ext fun _ => by simp [reQ]
  · exact ((imQ_run.comp hf).qadd (imQ_run.comp hg)).ext fun _ => by simp [imQ]

theorem integer_sub (hf : Run Zero f) (hg : Run Zero g) :
    Run Zero (fun a => f a - g a) := by
  apply integer_run
  · exact ((reQ_run.comp hf).qsub (reQ_run.comp hg)).ext fun _ => by simp [reQ]
  · exact ((imQ_run.comp hf).qsub (imQ_run.comp hg)).ext fun _ => by simp [imQ]

end BoundaryDomains.FiniteTest
