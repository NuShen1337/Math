import Statement.Foundations.FiniteTestSteps.IntegerAlphabet
import Theoretical.Foundations.Oracle.RatRules
import Theoretical.Foundations.Oracle.OracleSearch

/-! # Reading the two signed coordinates of a Gaussian integer -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {f g : A → GaussianInt} {n : A → ℕ}

theorem reQ_run : Run Zero reQ := by
  change Run Zero (fun p : (ℕ × ℕ) × ℕ × ℕ => reQ (codeValue p))
  exact (Run.fst.left.toRat.qsub Run.fst.right.toRat).ext fun p => by simp [codeValue,reQ]

theorem imQ_run : Run Zero imQ := by
  change Run Zero (fun p : (ℕ × ℕ) × ℕ × ℕ => imQ (codeValue p))
  exact (Run.snd.left.toRat.qsub Run.snd.right.toRat).ext fun p => by simp [codeValue,imQ]

theorem integer_eq (x y : GaussianInt) :
    reQ x = reQ y ∧ imQ x = imQ y ↔ x = y := by
  simp only [reQ,imQ,Int.cast_inj]
  exact ⟨fun h => Zsqrtd.ext h.1 h.2,fun h => by rw [h];simp⟩

theorem integer_run (hr : Run Zero (fun a => reQ (f a))) (hi : Run Zero (fun a => imQ (f a))) :
    Run Zero f := by
  have hy : Run Zero (@Prod.snd A GaussianInt) := Run.snd
  exact Run.of_graph (((hr.comp Run.fst).qeq (reQ_run.comp hy)).and
    ((hi.comp Run.fst).qeq (imQ_run.comp hy))) fun _ _ => integer_eq _ _

end BoundaryDomains.FiniteTest
