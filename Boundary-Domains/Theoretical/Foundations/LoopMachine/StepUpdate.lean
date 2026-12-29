import Theoretical.Foundations.LoopMachine.NextScope
import Theoretical.Foundations.LoopMachine.EraseStack
import Theoretical.Foundations.LoopMachine.RefillStack

/-! # Replacing a live register and returning all temporary slots -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

variable {A : Type} {B : Frame A} {w : A → Bits} {i : ℕ}

theorem WordProgram.write (h : WordProgram B w) (hi : i < B.top)
    (hb : Small B.mass (fun x => (B.bank x i).length)) :
    Can B.mass B.bank (fun x => put (B.bank x) i (w x)) := by
  let t := fun x => put (B.assign w x) i []
  have he : Small B.mass (fun x => (B.assign w x i).length) := by
    simpa only [Frame.assign,put_there hi.ne] using hb
  have ht : Small B.mass (fun x => (t x B.top).length) := by
    simpa only [t,Frame.assign,put_there hi.ne',put_here] using h.1
  have hut (x : A) : t x (B.top+1) = [] := by
    simp only [t,Frame.assign,put_there (show B.top+1 ≠ i from by omega),
      put_there (Nat.ne_of_gt (Nat.lt_succ_self _))]
    exact B.clear x _ (by omega)
  refine h.2.thenDo ((Can.clear he).thenDo ?_)
  apply (Can.refill hi.ne' (by omega : B.top ≠ B.top+1) (by omega)
    (fun _ => put_here _ _ _) hut ht).finish
  intro x
  simp only [Frame.assign,put_there hi.ne',put_here]
  rw [put_swap hi.ne,put_twice,put_twice,put_back (B.clear x _ le_rfl)]

end BoundaryDomains.Bounded.Stack
