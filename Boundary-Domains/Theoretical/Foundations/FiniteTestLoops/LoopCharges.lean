import Theoretical.Foundations.FiniteTestLoops.LoopCounters

/-! # The charged work bounds the value of each register -/

noncomputable section
namespace BoundaryDomains.Bounded

open scoped Classical

variable {A B C D : Type}

theorem iterate_le (m z : ℕ) (step : ℕ → ℕ → ℕ) (i : ℕ) : iterate m z step i ≤ m := by
  cases i <;> exact min_le_left _ _

theorem Code.eval_le_work (c : Code) (s : Tape) : c.eval s ≤ c.work s := by
  induction c generalizing s with
  | literal n => exact Nat.le_succ _
  | length =>
    simp only [eval,work,Tape.mass]
    omega
  | slot j =>
    rw [eval,work]
    exact (s.slot_bound _).trans (by omega)
  | read i =>
    rw [eval,work]
    exact (bool_small _).trans (by omega)
  | gate o a b ha hb =>
    rw [eval,work]
    exact (o.limit _ _).trans (Nat.pow_le_pow_left
      (Nat.succ_le_succ (Nat.add_le_add (ha s) (hb s))) _)
  | total n p _ hp =>
    rw [eval,work]
    apply mono_cube
    exact (Finset.sum_le_sum fun i _ => hp (s.push i)).trans (Nat.le_add_left _ _)
  | carry n m z p _ hm _ _ =>
    rw [eval,work]
    exact (iterate_le _ _ _ _).trans ((hm s).trans (mono_cube (by omega)))

theorem Code.one_step (c : Code) (s : Tape) : 0 < c.work s := by
  cases c <;> rw [work]
  all_goals first | omega | exact Nat.pow_pos (by omega)

end BoundaryDomains.Bounded
