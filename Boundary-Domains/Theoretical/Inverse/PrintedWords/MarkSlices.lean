import Theoretical.Inverse.FiniteControl.MachineJourney
import Statement.Inverse.CounterCode.StreamData

/-! # The two row markers delimit exactly one word -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

variable {g : ℕ → Mark} {l : List Action}

theorem split_frame (h : slice g a (n+2)=firstMark :: (l.map plain ++ [lastMark])) :
    slice g a (n+1)=firstMark :: l.map plain ∧ g (a+(n+1))=lastMark := by
  rw [slice_end,← List.cons_append] at h
  exact ⟨by simpa only [List.dropLast_concat] using congrArg List.dropLast h,
    by simpa only [List.getLast?_concat,Option.some.injEq] using congrArg List.getLast? h⟩

theorem frame_start (h : slice g a (n+1)=firstMark :: l.map plain) :
    g a=firstMark := by
  rw [slice_start] at h
  exact (List.cons.inj h).1

theorem frame_middle (h : slice g a (n+1)=firstMark :: l.map plain) (hj : j<n) :
    ∃ x : Action, g (a+(j+1))=plain x := by
  rw [slice_start] at h
  have he := slice_get (a:=a+1) g hj
  rw [(List.cons.inj h).2,List.getElem?_map,show a+1+j=a+(j+1) by omega] at he
  cases hx : l[j]? with
  | none => simp [hx] at he
  | some x => exact ⟨x,(Option.some.inj (by simpa [hx] using he : some (plain x)=_)).symm⟩

theorem frame_word (h : slice g a (n+1)=firstMark :: l.map plain) :
    readWord g a (n+1)=l.flatMap letters := by
  rw [readWord,h]
  simp [List.flatMap_map,firstMark,plain,letters]
  rfl

end BoundaryDomains.Counter
