import Theoretical.Inverse.PrintedWords.FindMarker
import Theoretical.Inverse.PrintedWords.WordSchedule

/-! # The receipt dates can be recovered without an oracle -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

open Effective
variable {g : ℕ → Mark} {T D : ℕ → ℕ} {W : ℕ → List Action}

theorem dates_computable (h : Printed g T)
    (hg : Run Zero (fun i => if (g i).endRow then 1 else (0:ℕ))) : Run Zero T := by
  obtain ⟨d,hd,he⟩ := find_marker h hg
  have hm (i : ℕ) : start T i+d (start T i)=T i := by rw [he,at_end h.inc]
  have hs : Run Zero (start T) := by
    refine Run.id.loop (T:=fun _ : ℕ => start T) (step:=fun z => z.2.2+d z.2.2+1)
      (.const (start T 0)) ((Run.snd.right.nadd (hd.comp Run.snd.right)).succ) ?_
    intro _ i
    change T i+1=start T i+d (start T i)+1
    rw [hm]
  exact (hs.nadd (hd.comp hs)).ext hm

theorem Typed.computable (h : Typed (printer p) T D W) : Run Zero T := by
  exact dates_computable h.valid (end_computable (engine p) (tag p))

end BoundaryDomains.Counter
