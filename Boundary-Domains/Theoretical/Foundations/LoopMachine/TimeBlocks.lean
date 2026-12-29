import Theoretical.Foundations.LoopMachine.RunBounds
import Theoretical.Foundations.LoopMachine.RunNames

/-! # One-step commands and a reserved register -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

variable {A : Type} {m : A → ℕ} {s t : A → Store}

theorem Can.pass (m : A → ℕ) (s : A → Store) : Can m s s :=
  Can.exact_time .pass (Small.const 1) fun _ => .pass _

theorem Can.push (m : A → ℕ) (s : A → Store) (i : ℕ) (b : Bool) :
    Can m s (fun a => put (s a) i (b :: s a i)) :=
  Can.exact_time (.push i b) (Small.const 1) fun _ => .push _ _ _

theorem Can.pop (m : A → ℕ) (s : A → Store) (i : ℕ) :
    Can m s (fun a => put (s a) i (s a i).tail) :=
  Can.exact_time (.pop i) (Small.const 1) fun _ => .pop _ _

theorem Can.insertAt (h : Can m s t) (r : ℕ) (u : A → Bits) :
    Can m (fun x => Stack.insertAt r (u x) (s x)) (fun x => Stack.insertAt r (u x) (t x)) := by
  obtain ⟨c,p,hp⟩ := h
  refine ⟨c.openAt r,p,fun x => ?_⟩
  obtain ⟨k,hk,hr⟩ := hp x
  exact ⟨k,hk,hr.openAt r _⟩

end BoundaryDomains.Bounded.Stack
