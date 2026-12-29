import Statement.Foundations.LoopMachine.MachineTape
import Theoretical.Foundations.LoopMachine.LoopFrameKeys
import Theoretical.Foundations.LoopMachine.UnaryActions
import Theoretical.Foundations.FiniteTestLoops.LoopCounters

/-! # Extending the input tape with a computed counter -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

variable {A D : Type} {B : Frame A} {P : Frame D} {π : D → A}
  {s : A → Tape} {n : A → ℕ}

theorem Available.view (hs : Available B s) (h : Access B P π) :
    Available P (fun y => s (π y)) := by
  refine ⟨h.words _ hs.word,fun i => h.number (hs.slots i),?_⟩
  have hm := hs.mass.view π
  simp only [h.sameMass] at hm
  exact hm

theorem Available.push (hs : Available B s) (hn : NumberProgram B n) :
    Available B (fun x => (s x).push (n x)) := by
  refine ⟨hs.word,?_,?_⟩
  · intro i
    cases i with
    | zero => exact hn
    | succ i => exact hs.slots i
  · exact ((hs.mass.add hn.small).add (Small.const 1)).mono fun _ => (Tape.push_mass _ _).le

theorem available_input (w : A → Bits) : Available (input w) (fun x => initial (w x)) := by
  have hb : Small (input w).mass (fun x => ((input w).bank x 0).length) := by
    simp only [input,put_here]
    exact Small.base _
  refine ⟨(WordProgram.register (B := input w) (i := 0) Nat.zero_lt_one hb).ext
    (fun x => put_here blank 0 (w x)),?_,?_⟩
  · intro i
    apply (NumberProgram.const _ 0).ext
    intro x
    simp [initial,Tape.atSlot]
  · exact (Small.base _).mono fun x => by simp [initial,Tape.mass,input]

end BoundaryDomains.Bounded.Stack
