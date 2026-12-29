import Theoretical.Foundations.LoopMachine.WordActions
import Theoretical.Foundations.LoopMachine.ChooseStack

/-! # Elementary operations on unary integers -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

variable {A : Type} {B : Frame A} {u v w : A → ℕ}

theorem NumberProgram.const (B : Frame A) (k : ℕ) : NumberProgram B (fun _ => k) :=
  WordProgram.literal _ (unary k)

theorem NumberProgram.succ (hu : NumberProgram B u) :
    NumberProgram B (fun x => u x+1) := by
  apply (WordProgram.cons hu true).ext
  intro x
  simp [unary,List.replicate_succ]

theorem NumberProgram.prev (hu : NumberProgram B u) :
    NumberProgram B (fun x => u x-1) := by
  apply (WordProgram.tail hu).ext
  intro x
  dsimp only
  cases u x <;> simp [unary,List.replicate_succ]

theorem unary_empty (n : ℕ) : unary n = [] ↔ n = 0 := by
  simp [unary]

theorem NumberProgram.zeroCase (hw : NumberProgram B w)
    (hu : NumberProgram B u) (hv : NumberProgram B v) :
    NumberProgram B (fun x => if w x = 0 then u x else v x) := by
  apply (WordProgram.branch hw none hu hv).ext
  intro x
  simp only [List.head?_eq_none_iff,unary_empty]
  split <;> rfl

end BoundaryDomains.Bounded.Stack
