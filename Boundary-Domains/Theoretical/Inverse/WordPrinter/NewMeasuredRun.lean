import Theoretical.Inverse.WordPrinter.ShiftRegisters

/-! # Each original step and its clock tick cost two instructions -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

theorem measure_steps (h : Exec p s t n w) (c : ℕ) :
    Exec (measure p) (push c s) (push (c+n) t) (2*n) w := by
  induction h generalizing c with
  | atom s i m x =>
    have hh := (tick s c).seq (Exec.atom (push (c+1) s) (i+1) m x)
    rw [push_step] at hh
    exact hh
  | @seq p q s t u i j v w _ _ hl hr =>
    have hh := (hl c).seq (hr (c+i))
    rw [measure, Nat.mul_add,← Nat.add_assoc c]
    exact hh
  | @done s i p hs =>
    have hz : push (c+1) s (i+1)=0 := hs
    exact (tick s c).seq (.done hz)
  | @more s t u i p n m v w hx _ he hl hr =>
    have hz : push (c+1) s (i+1)≠0 := hx
    have hh := (hl (c+1)).seq (tick t (c+1+n))
    have ht := hr (c+1+n)
    rw [measure] at ht
    have hm := he.steps
    have hq := (tick s c).seq (Exec.more hz hh (after_tick ht))
    rw [show c+(1+(n+m))=c+1+n+m by omega,
      show 2*(1+(n+m))=1+(1+((2*n+1)+(2*m-1))) by omega]
    simpa [measure] using hq

end BoundaryDomains.Counter
