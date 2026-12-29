import Theoretical.Inverse.FiniteControl.ClosedProgram
import Theoretical.Inverse.FiniteControl.OneInstruction
import Theoretical.Inverse.FiniteControl.WindowFacts

/-! # The entire tape and the next configuration of the machine -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

variable {Q : Type} [Fintype Q] {f : Q → Instruction Q} {z x y : Q} {l : List Mark}

theorem Journey.simulate (h : Journey (fun x => some (f x)) x s y t l)
    (hs : (machine f z).state a=snapshot f x s) :
    (machine f z).state (a+l.length)=snapshot f y t ∧
    slice (output (machine f z) (ink f)) a l.length=l := by
  induction h generalizing a with
  | nil => exact ⟨hs,rfl⟩
  | @cons x y s t l i he _ ih =>
    have hi : f x=i := Option.some.inj he
    subst i
    obtain ⟨hu,ht⟩ := ih (next_state f z x hs)
    rw [List.length_cons,slice_start,ht,here_label f z x hs]
    exact ⟨by rwa [show a+(l.length+1)=a+1+l.length by omega],rfl⟩

theorem frame (h : Exec p s t n w)
    (hs : (engine p).state a=snapshot (close (block p)) none s) :
    (engine p).state (a+(n+2))=snapshot (close (block p)) none t ∧
    ∃ l : List Action, l.length=n ∧ l.flatMap letters=w ∧
      slice (printer p) a (n+2)=firstMark :: (l.map plain ++ [lastMark]) := by
  obtain ⟨l,hn,hw,hl⟩ := closed_path h
  obtain ⟨ht,hf⟩ := hl.simulate hs
  simp only [List.length_cons,List.length_append,List.length_nil,List.length_map,hn] at ht hf
  exact ⟨ht,l,hn,hw,hf⟩

end BoundaryDomains.Counter
