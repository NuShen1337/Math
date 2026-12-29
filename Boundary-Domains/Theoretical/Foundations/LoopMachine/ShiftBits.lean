import Theoretical.Foundations.LoopMachine.StackSweep
import Theoretical.Foundations.LoopMachine.TimeBlocks

/-! # Reversing or counting the bits of a word -/

noncomputable section
namespace BoundaryDomains.Bounded.Stack

open scoped Classical

variable {i j : ℕ}

theorem shift_bits (h : i ≠ j) (s : Store) (w : Bits) (c : Bool) :
    Runs (.loop i (shiftOne i j c)) (put s i w)
      (put (put s j (revBits c w ++ s j)) i []) (4*w.length+1) := by
  induction w generalizing s with
  | nil =>
    have he : revBits c [] ++ s j = s j := by simp [revBits]
    rw [he,put_back (s := s) (i := j) rfl]
    exact .done (put_here _ _ _)
  | cons b w ih =>
    have ht := ih (put s j ((if c then true else b) :: s j))
    rw [put_here,put_twice] at ht
    rw [List.length_cons,show 4*(w.length+1)+1 = 1+3+(4*w.length+1) from by omega]
    rw [revBits_cons,List.append_assoc,List.singleton_append]
    exact .next (by simp [put_here]) (shift_one h _ _ _ _) ht

theorem Can.shift {A : Type} {m : A → ℕ} {s : A → Store}
    (h : i ≠ j) (c : Bool) (hu : Small m (fun x => (s x i).length)) :
    Can m s (fun x => put (put (s x) j (revBits c (s x i) ++ s x j)) i []) := by
  apply Can.exact_time (.loop i (shiftOne i j c)) (((Small.const 4).mul hu).add (Small.const 1))
  intro x
  have hr := shift_bits h (s x) (s x i) c
  rwa [put_back (s := s x) (i := i) rfl] at hr

end BoundaryDomains.Bounded.Stack
