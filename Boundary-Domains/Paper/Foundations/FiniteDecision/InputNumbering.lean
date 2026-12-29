import Theoretical.Foundations.FiniteDecision.TapeRuns
import Theoretical.Foundations.FiniteDecision.ClauseNumbers
import Theoretical.Foundations.FiniteDecision.ClauseCode

/-! # Effective access to every field of every inversion instance -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem inversion_numbering :
    Function.Surjective readTape ∧ Function.Injective inversionCode ∧
      Run Zero (fun a => (readTape a).vars) ∧ Run Zero (fun a => (readTape a).count) ∧
      Run Zero (fun x : Tape × ℕ => readNumber (readTape x.1) x.2) ∧
      ∀ a (i : Fin (readTape a).count),
        readNumber (readTape a) i = clauseNumber ((readTape a).clause i) := by
  exact ⟨tape_onto,inversion_injective,Run.fst.ext (fun a => (tape_vars a).symm),
    count_run,position_run,fun _ i => by simp [readNumber,i.isLt]⟩

end BoundaryDomains.FiniteTest
