import Theoretical.Foundations.LoopMachine.NextScope
import Statement.Foundations.LoopMachine.LoopState
import Theoretical.Foundations.LoopMachine.EraseStack
import Theoretical.Foundations.LoopMachine.UnaryActions

/-! # Initial and terminal states of a counted loop -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

variable {A : Type} {B : Frame A} {n : A → ℕ} {v : A → ℕ → Bits}

theorem loop_counter (B : Frame A) (n : A → ℕ) (v : A → ℕ → Bits) (x : A) (j : ℕ) :
    loopState B n v x j (B.top+1) = unary (n x-j) := by
  unfold loopState
  rw [put_there (by omega : B.top+1 ≠ B.top+2),put_here]

theorem loop_start (hn : NumberProgram B n) (hv : WordProgram B (fun x => v x 0)) :
    Can B.mass B.bank (fun x => loopState B n v x 0) := by
  apply hv.2.thenDo
  apply (hn.up (fun x => v x 0)).2.finish
  intro x
  let t := (B.extend (fun a => v a 0)).extend (fun a => unary (n a))
  have he := put_back (t.clear x (B.top+2) le_rfl)
  rw [loopState,Nat.sub_zero]
  exact he.symm

theorem loop_end (hn : Small B.mass n) (v : A → ℕ → Bits) :
    Can B.mass (fun x => loopState B n v x (n x)) (B.assign (fun x => v x (n x))) := by
  have hb : Small B.mass (fun x => (loopState B n v x (n x) (B.top+2)).length) := by
    simpa only [loopState,put_here,unary_length] using hn
  apply (Can.clear hb).finish
  intro x
  let t := B.extend (fun a => v a (n a))
  rw [loopState,Nat.sub_self,put_twice]
  have h₁ : put (t.bank x) (B.top+1) (unary 0) = t.bank x :=
    put_back (t.clear x _ le_rfl)
  change put (put (t.bank x) (B.top+1) (unary 0)) (B.top+2) [] = t.bank x
  rw [h₁,put_back (t.clear x _ (by change B.top+1 ≤ B.top+2; omega))]

end BoundaryDomains.Bounded.Stack
