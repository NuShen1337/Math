import Theoretical.Inverse.ContestWords.PrimSamples
import Theoretical.Inverse.ContestWords.ComputeAnswers
import Theoretical.Inverse.PrintLanguage.DigitWords

/-! # All questions in a computable row -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

open Payment Effective
variable {C : Contest} {L : ℕ → Contest}

theorem compute_questions (h : ContestData L) :
    Computable (fun i => spell (questions (L i))) := by
  exact spell_range (v:=fun i j => Request.question (answers (L i) j))
    h.questions.computable (question_primitive.to_comp.comp (compute_answers h))

end BoundaryDomains.Counter
