import Theoretical.Inverse.FiniteControl.AtomicPath

/-! # Joining an exit to the next entry -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

variable {b d : Block} {Q : Type} {g : Net Q}

theorem Through.embed (h : Through b s t n w) (j : Option b.PC → Q)
    (hg : ∀ x, g (j (some x))=some ((b.code x).relabel j)) :
    Walk g (j (some b.entry)) s (j none) t n w := by
  refine Walk.lift h j ?_
  rintro (_|x) a ha
  · cases ha
  · change some (b.code x)=some a at ha
    rw [← Option.some.inj ha]
    exact hg x

theorem Through.serial (h : Through b s t n w) (h' : Through d t u m w') :
    Through (Counter.serial b d) s u (n+m) (w++w') := by
  have hf := h.embed (g:=(Counter.serial b d).net) (front b d) (fun _ => rfl)
  have hg := h'.embed (g:=(Counter.serial b d).net)
    (Option.map (Sum.inr (α:=b.PC))) (fun _ => rfl)
  exact hf.append hg

end BoundaryDomains.Counter
