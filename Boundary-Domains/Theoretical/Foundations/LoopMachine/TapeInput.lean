import Theoretical.Foundations.FiniteTestLoops.LoopTotal
import Theoretical.Foundations.LoopMachine.TapeSetup
import Theoretical.Foundations.LoopMachine.StackTests
import Theoretical.Foundations.LoopMachine.WordLength

/-! # A common polynomial bound for the body of a sum -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

open Polynomial

variable {A : Type} {B : Frame A} {s : A → Tape} {n : A → ℕ}

theorem Available.bound (hs : Available B s) (hn : NumberProgram B n) (c : Code) :
    ∃ l, Small B.mass l ∧ ∀ x i, i < n x → c.eval ((s x).push i) ≤ l x := by
  obtain ⟨p,hp⟩ := c.runtime
  obtain ⟨q,hq⟩ := (hs.mass.add hn.small).add (Small.const 1)
  refine ⟨fun x => (p.comp q).eval (B.mass x), ⟨p.comp q,fun _ => le_rfl⟩,?_⟩
  intro x i hi
  dsimp only
  rw [eval_comp]
  apply (c.eval_le_work _).trans
  apply hp
  rw [Tape.push_mass]
  exact (Nat.succ_le_succ (Nat.add_le_add_left hi.le _)).trans (hq x)

theorem Available.read (hs : Available B s) (hn : NumberProgram B n) :
    NumberProgram B (fun x => ((s x).atBit (n x)).toNat) :=
  hs.word.atIndex hn

end BoundaryDomains.Bounded.Stack
