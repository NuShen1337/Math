import Theoretical.Inverse.FiniteControl.StructuredProgram

/-! # Inserting the two row markers -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

variable {b : Block}

theorem header (b : Block) (s : File) :
    Journey (fun x => some (close b x)) none s (some (some b.entry)) s [firstMark] := by
  refine Journey.cons (i:=close b none) rfl ?_
  rw [show (close b none).act s=s from keep_file s 0]
  exact .nil _ _

theorem footer (b : Block) (s : File) :
    Journey (fun x => some (close b x)) (some none) s none s [lastMark] := by
  refine Journey.cons (i:=close b (some none)) rfl ?_
  rw [show (close b (some none)).act s=s from keep_file s 0]
  exact .nil _ _

theorem closed_path (h : Exec p s t n w) :
    ∃ l : List Action, l.length=n ∧ l.flatMap letters=w ∧
      Journey (fun x => some (close (block p) x)) none s none t
        (firstMark :: (l.map plain ++ [lastMark])) := by
  obtain ⟨l,hl,hn,hw⟩ := h.through.embed (g:=fun x => some (close (block p) x))
    some (fun _ => rfl)
  exact ⟨l,hn,hw,(header _ s).append (hl.append (footer _ t))⟩

end BoundaryDomains.Counter
