import Theoretical.Inverse.ContestWords.ContestWordInput
import Theoretical.Inverse.ContestWords.ContestSpelling
import Theoretical.Inverse.PrintedWords.EffectiveDates

/-! # A fixed machine with effective long intervals between contests -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

open Payment Effective
variable {C : Contest} {L : ℕ → Contest}

theorem contest_printer (h : ContestData L) :
    ∃ p T, Run Zero T ∧ GamePrint (printer p) T L ∧
      ∀ i, (i+2)^3*(T i+1) ≤ T (i+1) := by
  have hd := ((slots_run h).nadd h.questions).computable
  obtain ⟨p,T,hp⟩ := word_printer hd (contest_computable h)
  refine ⟨p,T,hp.computable,⟨hp.valid,fun i => ?_,fun i => ?_,fun i => ?_⟩,hp.separation⟩
  · have hi := hp.enough i
    omega
  · have hi := hp.enough i
    omega
  exact hp.spelling i (encodes_contest _)

end BoundaryDomains.Counter
