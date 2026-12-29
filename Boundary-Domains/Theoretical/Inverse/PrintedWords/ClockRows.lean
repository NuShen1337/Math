import Theoretical.Inverse.PrintedWords.MarkSlices
import Theoretical.Inverse.PrintedWords.LayerRuns

/-! # No spurious markers in a printed row -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

variable {D : ℕ → ℕ} {W : ℕ → List Action} {S : ℕ → File}

theorem Stream.first (h : Stream p D W S) (i : ℕ) :
    printer p (start (dates S) i)=firstMark := by
  obtain ⟨l,_,_,hl⟩ := h.tape i
  exact frame_start (split_frame hl).1

theorem Stream.last (h : Stream p D W S) (i : ℕ) :
    printer p (dates S i)=lastMark := by
  obtain ⟨l,_,_,hl⟩ := h.tape i
  rw [date_eq]
  exact (split_frame hl).2

theorem Stream.printed (h : Stream p D W S) : Printed (printer p) (dates S) := by
  refine ⟨dates_inc S,fun i => ?_,fun i j hj hj' => ?_,fun i j hj => ?_,fun i => ?_⟩
  · rw [h.first]; rfl
  · rw [date_width] at hj'
    rcases hj'.eq_or_lt with rfl|hlt
    · rw [← date_eq,h.last]; rfl
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    obtain ⟨l,_,_,hl⟩ := h.tape i
    obtain ⟨x,hx⟩ := frame_middle (split_frame hl).1 (show k<span S i by omega)
    rw [hx]
    rfl
  · rw [date_width] at hj
    cases j with
    | zero => rw [add_zero,h.first]; rfl
    | succ k =>
      obtain ⟨l,_,_,hl⟩ := h.tape i
      obtain ⟨x,hx⟩ := frame_middle (split_frame hl).1 (show k<span S i by omega)
      rw [hx]
      rfl
  · rw [h.last]; rfl

end BoundaryDomains.Counter
