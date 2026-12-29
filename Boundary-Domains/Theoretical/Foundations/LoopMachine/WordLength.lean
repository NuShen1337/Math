import Theoretical.Foundations.LoopMachine.NextScope
import Theoretical.Foundations.LoopMachine.RefillStack

/-! # Encoding the length of a computed word in unary -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

variable {A : Type} {B : Frame A} {w : A → Bits}

theorem WordProgram.size (h : WordProgram B w) :
    NumberProgram B (fun x => (w x).length) := by
  have hf := h.up (fun _ => [])
  have hs : Can B.mass B.bank (fun x => put (B.bank x) (B.top+1) (w x)) := by
    apply hf.2.replace
    · exact fun x => put_back (B.clear x _ le_rfl)
    · intro x
      simp only [Frame.assign,Frame.extend,put_back (B.clear x B.top le_rfl)]
  have hb : Small B.mass (fun x => (put (B.bank x) (B.top+1) (w x) (B.top+1)).length) := by
    simpa only [put_here] using h.1
  refine ⟨h.1.mono (fun _ => (unary_length _).le),hs.thenDo ?_⟩
  apply (Can.shift (j := B.top) (by omega : B.top+1 ≠ B.top) true hb).finish
  intro x
  rw [put_here,put_there (Nat.ne_of_lt (Nat.lt_succ_self _)),B.clear x _ le_rfl,
    List.append_nil,put_swap (show B.top+1 ≠ B.top from by omega),put_twice]
  rw [put_back (s := put (B.bank x) B.top _) (i := B.top+1)
    ((put_there (Nat.ne_of_gt (Nat.lt_succ_self _)) _ _).trans (B.clear x _ (by omega)))]
  rfl

end BoundaryDomains.Bounded.Stack
