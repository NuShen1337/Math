import Statement.Inverse.CounterCode.ContestRows

/-! # The increasing list of labels belonging to one question -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

open Payment Effective
variable {C : Contest} {L : ℕ → Contest}

theorem answer_membership (C : Contest) (j : Fin C.questions) (i : ℕ) :
    i ∈ answers C j.val ↔ i ∈ questionList C.game j := by
  simp only [answers,List.mem_filter,List.mem_range,decide_eq_true_eq,
    questionList,List.mem_map,mem_sort,Game.answers,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨hi,he⟩
    refine ⟨⟨i,hi⟩,Fin.ext ?_,rfl⟩
    simpa [Contest.ownerAt,hi] using he
  rintro ⟨a,ha,rfl⟩
  exact ⟨a.isLt,by simp [Contest.ownerAt,a.isLt,ha]⟩

theorem answers_eq (C : Contest) (j : Fin C.questions) :
    answers C j.val=questionList C.game j := by
  apply List.Pairwise.eq_of_mem_iff (r:=fun (x y : ℕ) => x<y)
  · exact List.pairwise_lt_range.filter _
  · rw [questionList,List.pairwise_map]
    exact (Finset.sortedLT_sort _).pairwise
  exact answer_membership C j

end BoundaryDomains.Counter
