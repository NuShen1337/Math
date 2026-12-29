import Theoretical.Foundations.LoopMachine.LoopScope
import Theoretical.Foundations.LoopMachine.LoopResult
import Theoretical.Foundations.LoopMachine.TimeRepeat

/-! # Bounded iteration with a word or a unary accumulator -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

variable {A : Type} {B : Frame A} {n l : A → ℕ}

theorem WordProgram.counted (hn : NumberProgram B n) (v : A → ℕ → Bits)
    (start : WordProgram B (fun x => v x 0))
    (hl : Small B.mass l) (hlim : ∀ x i, i ≤ n x → (v x i).length ≤ l x)
    (step : ∀ {D : Type} (P : Frame D) (π : D → A) (j : D → ℕ),
      (∀ y, j y < n (π y)) → Access B P π → NumberProgram P j →
      WordProgram P (fun y => v (π y) (j y)) →
      WordProgram P (fun y => v (π y) (j y + 1))) :
    WordProgram B (fun x => v x (n x)) := by
  have hs := compile_step hn.small hl hlim step
  have ht := Can.repeat_until (B.top+1) (loopState B n v) hn.small
    (fun x => by rw [loop_counter,Nat.sub_self]; rfl)
    (fun x i hi => by rw [loop_counter, Ne, unary_empty]; omega) hs
  exact ⟨hl.mono (fun x => hlim x _ le_rfl),
    (loop_start hn start).thenDo (ht.thenDo (loop_end hn.small v))⟩

theorem NumberProgram.counted (hn : NumberProgram B n) (v : A → ℕ → ℕ)
    (start : NumberProgram B (fun x => v x 0))
    (hl : Small B.mass l) (hlim : ∀ x i, i ≤ n x → v x i ≤ l x)
    (step : ∀ {D : Type} (P : Frame D) (π : D → A) (j : D → ℕ),
      (∀ y, j y < n (π y)) → Access B P π → NumberProgram P j →
      NumberProgram P (fun y => v (π y) (j y)) →
      NumberProgram P (fun y => v (π y) (j y + 1))) :
    NumberProgram B (fun x => v x (n x)) := by
  apply WordProgram.counted hn (fun x j => unary (v x j)) start hl _ step
  intro x i hi
  rw [unary_length]
  exact hlim _ _ hi

end BoundaryDomains.Bounded.Stack
