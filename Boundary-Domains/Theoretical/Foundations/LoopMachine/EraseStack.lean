import Theoretical.Foundations.LoopMachine.TimeBlocks

/-! # Removing all the symbols of a stack in linear time -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

theorem erase_run (s : Store) (i : ℕ) (w : Bits) :
    Runs (.loop i (.pop i)) (put s i w) (put s i []) (2*w.length+1) := by
  induction w with
  | nil => exact .done (put_here _ _ _)
  | cons b w ih =>
    have h : Runs (.pop i) (put s i (b :: w)) (put s i w) 1 := by
      simpa only [put_here,List.tail_cons,put_twice] using Runs.pop (put s i (b :: w)) i
    rw [List.length_cons, show 2*(w.length+1)+1 = 1+1+(2*w.length+1) from by omega]
    exact .next (by simp [put_here]) h ih

theorem Can.clear {A : Type} {m : A → ℕ} {s : A → Store} {i : ℕ}
    (h : Small m (fun x => (s x i).length)) :
    Can m s (fun x => put (s x) i []) := by
  apply Can.exact_time (.loop i (.pop i)) (((Small.const 2).mul h).add (Small.const 1))
  intro x
  have hr := erase_run (s x) i (s x i)
  rwa [put_back (s := s x) (i := i) rfl] at hr

end BoundaryDomains.Bounded.Stack
