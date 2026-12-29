import Theoretical.Inverse.Specialize.TimedSpecialization
import Theoretical.Inverse.ContestWords.ContestPrinter

/-! # Computable contest dates for every index in a single tape -/

namespace BoundaryDomains.Counter

open Controller Effective

theorem contest_template {L : ℕ → Contest} (h : ContestData L) :
    ∃ P : Template, ∀ e, ∃ T, Run Zero T ∧
      GamePrint (printer (P.atIndex e)) T (sectionAt L e) ∧
      ∀ i, (i+2)^3*(T i+1) ≤ T (i+1) := by
  have hd := ((slots_run h).nadd h.questions).computable
  obtain ⟨P,hP⟩ := word_template hd (contest_computable h)
  refine ⟨P,fun e => ?_⟩
  obtain ⟨T,ht⟩ := hP e
  refine ⟨T,ht.computable,⟨ht.valid,fun i => ?_,fun i => ?_,fun i => ?_⟩,ht.separation⟩
  · have hi := ht.enough i
    simp only [sectionAt] at hi ⊢
    omega
  · have hi := ht.enough i
    simp only [sectionAt] at hi ⊢
    omega
  exact ht.spelling i (encodes_contest _)

end BoundaryDomains.Counter
