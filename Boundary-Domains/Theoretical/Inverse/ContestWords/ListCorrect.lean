import Theoretical.Inverse.ContestWords.AnswerRows

/-! # Recovering the question tests without changing the order of labels -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

open Payment Effective
variable {C : Contest} {L : ℕ → Contest}

theorem mem_questions (x : Request) (C : Contest) :
    x ∈ questions C ↔ ∃ j, x=.question (questionList C.game j) := by
  simp only [questions,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨⟨j,hj⟩,congrArg Request.question (answers_eq C ⟨j,hj⟩)⟩
  rintro ⟨j,rfl⟩
  exact ⟨j.val,j.isLt,congrArg Request.question (answers_eq _ _)⟩

end BoundaryDomains.Counter
