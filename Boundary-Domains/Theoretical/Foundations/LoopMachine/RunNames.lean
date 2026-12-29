import Theoretical.Foundations.LoopMachine.StackNames

/-! # A spare stack can be inserted at any position without changing the time -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

theorem Runs.openAt {c : Command} {s t : Store} {k : ℕ}
    (h : Runs c s t k) (r : ℕ) (u : Bits) :
    Runs (c.openAt r) (insertAt r u s) (insertAt r u t) k := by
  induction h with
  | pass => exact .pass _
  | push s i b =>
    rw [insert_put,← insert_read r u s i]
    exact .push _ _ _
  | pop s i =>
    rw [insert_put,← insert_read r u s i]
    exact .pop _ _
  | read s i j =>
    rw [insert_put,← insert_read r u s i,← insert_read r u s j]
    exact .read _ _ _
  | seq _ _ a b => exact .seq a b
  | @branch p q s t i k b _ ih =>
    rw [Command.openAt]
    apply Runs.branch
    rw [insert_read]
    simpa only [apply_ite (Command.openAt r)] using ih
  | done h => exact .done ((insert_read _ _ _ _).trans h)
  | next hn _ _ a b =>
    rw [Command.openAt]
    exact .next (by rw [insert_read]; exact hn) a b

end BoundaryDomains.Bounded.Stack
