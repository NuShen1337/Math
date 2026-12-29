import Statement.Foundations.LoopMachine.StackContext
import Theoretical.Foundations.LoopMachine.TimeBlocks

/-! # Previously computed expressions may use an enlarged register frame -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

variable {A D : Type} {B : Frame A} {u v : A → Bits} {f g : A → ℕ}

theorem WordProgram.ext (h : WordProgram B u) (he : ∀ x, u x = v x) : WordProgram B v := by
  rw [← funext he]
  exact h

theorem WordProgram.view (h : WordProgram B u) (π : D → A) :
    WordProgram (B.view π) (fun x => u (π x)) :=
  ⟨h.1.view π,h.2.view π⟩

theorem WordProgram.up (h : WordProgram B u) (w : A → Bits) :
    WordProgram (B.extend w) u := by
  refine ⟨h.1,(h.2.insertAt B.top w).replace ?_ ?_⟩
  · intro x
    exact insert_clear (B.clear x) _
  · intro x
    unfold Frame.assign
    rw [insert_put,insert_clear (B.clear x)]
    simp [Frame.extend,Frame.assign,nextSlot]

theorem unary_length (n : ℕ) : (unary n).length = n := by
  simp [unary]

theorem NumberProgram.small (hf : NumberProgram B f) : Small B.mass f := by
  exact hf.1.mono (fun _ => (unary_length _).ge)

theorem NumberProgram.ext (h : NumberProgram B f) (he : ∀ x, f x = g x) :
    NumberProgram B g := by
  rw [← funext he]
  exact h

theorem NumberProgram.view (h : NumberProgram B f) (π : D → A) :
    NumberProgram (B.view π) (fun x => f (π x)) :=
  WordProgram.view h π

theorem NumberProgram.up (h : NumberProgram B f) (w : A → Bits) :
    NumberProgram (B.extend w) f :=
  WordProgram.up h w

end BoundaryDomains.Bounded.Stack
