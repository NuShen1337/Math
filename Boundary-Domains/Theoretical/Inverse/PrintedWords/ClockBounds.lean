import Statement.Inverse.CounterCode.StreamData
import Theoretical.Inverse.WordPrinter.ClockDelay

/-! # Absolute dates and the counter at the end of a row -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

variable {D : ℕ → ℕ} {W : ℕ → List Action} {S : ℕ → File}

theorem date_eq (S : ℕ → File) (i : ℕ) :
    dates S i=start (dates S) i+(span S i+1) := by
  cases i with
  | zero => simp [dates,start]
  | succ => rfl

theorem dates_inc (S : ℕ → File) : StrictMono (dates S) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [dates]
  omega

theorem date_width (S : ℕ → File) (i : ℕ) : duration (dates S) i=span S i+1 := by
  unfold duration
  rw [date_eq]
  omega

theorem date_bounds (h : Stream p D W S) (i : ℕ) :
    S (i+1) 0 ≤ dates S i ∧ dates S i ≤ 5*S (i+1) 0 := by
  have hh := (delay_lower D i (S i 0)).2.2.trans (h.wait i)
  induction i with
  | zero =>
    rw [dates,span]
    omega
  | succ i ih =>
    have hx := ih ((delay_lower D i (S i 0)).2.2.trans (h.wait i))
    rw [dates,span]
    omega

theorem date_separation (h : Stream p D W S) (i : ℕ) :
    (i+2)^3*(dates S i+1) ≤ dates S (i+1) := by
  have hi := (date_bounds h i).2
  calc
    _ ≤ (i+2)^3*(128*((S (i+1) 0)+1)) := Nat.mul_le_mul_left _ (by omega)
    _ = 128*(i+2)^3*(S (i+1) 0+1) := by ring
    _ ≤ 128*(i+1+2)^4*(S (i+1) 0+1) := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (by gcongr <;> omega))
    _ ≤ _ := (delay_lower D (i+1) (S (i+1) 0)).2.1.trans
      ((h.wait _).trans (date_bounds h _).1)

end BoundaryDomains.Counter
