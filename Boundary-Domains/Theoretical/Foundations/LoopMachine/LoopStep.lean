import Theoretical.Foundations.LoopMachine.LoopFrameKeys
import Theoretical.Foundations.LoopMachine.StepUpdate

/-! # One update, one decrement and one increment -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

variable {A : Type} {B : Frame A} {w u : A → Bits} {r j : A → ℕ}

theorem unary_succ (a : ℕ) : unary (a+1) = true :: unary a := by
  simp [unary,List.replicate_succ]

theorem unary_tail (a : ℕ) : (unary a).tail = unary (a-1) := by
  cases a <;> simp [unary,List.replicate_succ]

theorem step_body (hs : Small B.mass (fun x => (w x).length))
    (hu : WordProgram (active B w r j) u) :
    Can B.mass (active B w r j).bank
      (active B u (fun x => r x-1) (fun x => j x+1)).bank := by
  have hc : Small (active B w r j).mass (fun x => ((active B w r j).bank x B.top).length) := by
    simp only [active_at]
    exact hs
  have ht := hu.write (i := B.top) (show B.top < B.top+3 from by omega) hc
  apply ht.thenDo
  apply (Can.pop _ _ (B.top+1)).thenDo
  apply (Can.push _ _ (B.top+2) true).finish
  intro x
  funext k
  simp only [active,Frame.extend,Frame.assign,put,unary_succ]
  split_ifs <;> first | rfl | omega | exact unary_tail _

end BoundaryDomains.Bounded.Stack
