import Theoretical.Inverse.CounterCode.SeqRun

/-! # A reset loop has a known duration, including its last test -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

theorem reset_time (s : File) (i : ℕ) :
    Exec (clear i) s (write s i 0) (2*s i+1) [] := by
  induction he : s i generalizing s with
  | zero =>
    have h : write s i 0=s := by rw [← he,back]
    rw [h]
    exact Exec.done he
  | succ a ih =>
    have hx : Exec (lower i) s (write s i a) 1 [] := by
      have hr : Exec (lower i) s (write s i (s i-1)) 1 [] := Exec.atom _ _ _ _
      rwa [he,Nat.add_sub_cancel] at hr
    have hh := Exec.more (by omega : s i≠0) hx (ih (write s i a) (here _ _ _))
    rw [replace,show 1+(1+(2*a+1))=2*(a+1)+1 by omega] at hh
    exact hh

theorem reset (s : File) (i : ℕ) : Does (clear i) s (write s i 0) :=
  ⟨_,reset_time s i⟩

theorem lower_succ (h : s i=a+1) : Exec (lower i) s (write s i a) 1 [] := by
  have hr : Exec (lower i) s (write s i (s i-1)) 1 [] := Exec.atom _ _ _ _
  rwa [h,Nat.add_sub_cancel] at hr

end BoundaryDomains.Counter
