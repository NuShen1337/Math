import Theoretical.Inverse.PrintedWords.ClockRows
import Theoretical.Inverse.WordPrinter.RowClock

/-! # A finite machine printing a computable word at every date -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

variable {D : ℕ → ℕ} {W : ℕ → List Action} {S : ℕ → File}

theorem Stream.typed (h : Stream p D W S) : Typed (printer p) (dates S) D W := by
  refine ⟨h.printed,fun i => ?_,date_separation h,fun i => ?_,fun i => ?_⟩
  · exact (delay_lower D i _).1.trans ((h.wait i).trans (date_bounds h i).1)
  · obtain ⟨l,_,hw,hl⟩ := h.tape i
    rw [date_width]
    exact (frame_word (split_frame hl).1).trans hw
  rw [h.last]
  rfl

theorem word_printer (hd : Computable D) (hw : Computable W) :
    ∃ p T, Typed (printer p) T D W := by
  obtain ⟨p,S,h⟩ := stream hd hw
  exact ⟨p,dates S,h.typed⟩

end BoundaryDomains.Counter
