import Statement.Inverse.CounterCode.DelayCode
import Theoretical.Inverse.CounterCode.SeqRun

/-! # A separate counter for the number of instructions -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

theorem push_step (s : File) (c : ℕ) (m : Motion) (i : ℕ) :
    modifyAt (push c s) (i+1) m=push c (modifyAt s i m) := by
  funext j
  cases j with
  | zero => simp [modifyAt,write,push]
  | succ j => simp [modifyAt,write,push]

theorem tick (s : File) (c : ℕ) : Exec (bump 0) (push c s) (push (c+1) s) 1 [] := by
  have he : modifyAt (push c s) 0 .inc=push (c+1) s := by
    funext j
    cases j <;> simp [modifyAt,write,push,Motion.perform]
  rw [← he]
  exact Exec.atom _ _ _ _

theorem after_tick {c : ℕ} (h : Exec (.seq (bump 0) p) (push c s) t n w) :
    Exec p (push (c+1) s) t (n-1) w := by
  cases h with
  | seq hi hp =>
    cases hi
    have he : modifyAt (push c s) 0 .inc=push (c+1) s := by
      funext j
      cases j <;> simp [modifyAt,write,push,Motion.perform]
    rw [← he]
    simpa [letters] using hp

end BoundaryDomains.Counter
