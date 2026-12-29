import Statement.Foundations.LoopMachine.StackMoves
import Theoretical.Foundations.LoopMachine.StoreUpdate

/-! # The exact effect of taking one symbol from a source stack -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

variable {i j k : ℕ}

theorem shift_one (h : i ≠ j) (s : Store) (b : Bool) (w : Bits) (count : Bool) :
    Runs (shiftOne i j count) (put s i (b::w))
      (put (put s j ((if count then true else b) :: s j)) i w) 3 := by
  let t := put (put s i (b::w)) j ((if count then true else b) :: s j)
  have hw : Runs (if count then .push j true else .read i j) (put s i (b::w)) t 1 := by
    cases count
    · simpa [t,put_here,put_there h.symm] using Runs.read (put s i (b::w)) i j
    · simpa [t,put_there h.symm] using Runs.push (put s i (b::w)) j true
  refine .seq hw (show Runs (.pop i) t _ 1 from ?_)
  have hp := Runs.pop t i
  unfold t at *
  rw [put_there h,put_here,List.tail_cons,put_swap h,put_twice] at hp
  rw [put_swap h]
  exact hp

theorem revBits_cons (b c : Bool) (w : Bits) :
    revBits c (b :: w) = revBits c w ++ [if c then true else b] := by
  cases c <;> simp [revBits,List.replicate_succ']

end BoundaryDomains.Bounded.Stack
