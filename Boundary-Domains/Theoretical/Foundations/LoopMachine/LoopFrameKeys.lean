import Statement.Foundations.LoopMachine.LoopState
import Theoretical.Foundations.LoopMachine.ReadRegister

/-! # Exposing the loop index and the live word to a loop body -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

variable {A D : Type} {B : Frame A} {P : Frame D} {π : D → A}
  {w : A → Bits} {r j : A → ℕ}

theorem Access.number (h : Access B P π) {n : A → ℕ} (g : NumberProgram B n) :
    NumberProgram P (fun y => n (π y)) :=
  h.words _ g

theorem active_access (B : Frame A) (π : D → A) (w : D → Bits) (r j : D → ℕ) :
    Access B (active (B.view π) w r j) π := by
  refine ⟨fun _ => rfl,?_⟩
  intro u hu
  exact (((hu.view π).up w).up _).up _

theorem active_word (h : Small B.mass (fun x => (w x).length)) :
    WordProgram (active B w r j) w :=
  ((WordProgram.last (B := B) h).up _).up _

theorem active_index (h : Small B.mass j) :
    NumberProgram (active B w r j) j :=
  NumberProgram.last (B := (B.extend w).extend (fun x => unary (r x))) h

theorem active_at (B : Frame A) (w : A → Bits) (r j : A → ℕ) (x : A) :
    (active B w r j).bank x B.top = w x := by
  simp only [active,Frame.extend,Frame.assign,put]
  split_ifs <;> first | rfl | omega

end BoundaryDomains.Bounded.Stack
