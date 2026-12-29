import Theoretical.Inverse.ContestWords.CertMembers
import Theoretical.Inverse.ContestWords.TestMembers
import Theoretical.Inverse.ContestWords.ListCorrect
import Theoretical.Inverse.PrintLanguage.PhraseTrace

/-! # The computed test list is exactly the contest specification -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

open Payment Effective
variable {C : Contest} {L : ℕ → Contest}

theorem contest_membership (x : Request) (C : Contest) :
    gameRows C.game x ↔ x ∈ contestTests C ∧ x≠.skip := by
  simp only [contestTests,List.mem_append,mem_shifts,mem_squares,mem_questions,
    mem_inside,mem_certs]
  cases x <;> simp [gameRows,Contest.slots,certRow,eq_comm]

theorem encodes_contest (C : Contest) : encodes (contestWord C) 0 (gameRows C.game) := by
  exact encodes_all _ _ (fun x => contest_membership x C)

end BoundaryDomains.Counter
