import Theoretical.Inverse.Specialize.RowSpecialization
import Theoretical.Inverse.PrintedWords.WordSchedule

/-! # One finite template for all sections of a computable sequence -/

namespace BoundaryDomains.Counter

open Controller

variable {D : ℕ → ℕ} {W : ℕ → List Action}

theorem word_template (hd : Computable D) (hw : Computable W) :
    ∃ P : Template, ∀ e, ∃ T,
      Typed (printer (P.atIndex e)) T (sectionAt D e) (sectionAt W e) := by
  obtain ⟨P,hP⟩ := specialized_body hd hw
  refine ⟨P,fun e => ?_⟩
  obtain ⟨S,hS⟩ := stream_of_run (measure_body (hP e))
  exact ⟨dates S,hS.typed⟩

end BoundaryDomains.Counter
