import Theoretical.Foundations.GameCoding.NumberAnswers
import Theoretical.Foundations.GameCoding.FiniteRead

/-! # The directed numerical test agrees with both branches of the game graph -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation
open scoped Classical

variable {A B : Type} [Alphabet A] [Alphabet B] {X : Oracle}
  {V : Type} {m n d k : ℕ} {T : Graph} {G : Arena m n}

theorem Games.test_at (H : Games) (e) (u v : Node (H.questions e) (H.answers e)) :
    H.test e (number _ _ u).val (number _ _ v).val ↔ (H.arena e).test u v := by
  rcases v with _|⟨y,b⟩
  · cases u <;> simp [Games.test,number_none,Arena.test]
  · rcases u with _|⟨x,a⟩
    · simp only [Games.test,number_positive,number_none,H.question_index,H.answer_index,
        H.rejection,Arena.test,lt_self_iff_false,or_false,false_and,
        true_and]
    · have hn := (number_positive x a).ne'
      simp only [Games.test,number_positive,hn,H.question_index,H.answer_index,
        H.rejection,Arena.test,Fin.val_inj,false_and,false_or,true_and]

end BoundaryDomains.Effective
