import Theoretical.Inverse.PrintLanguage.AppendTrace

/-! # Printing a unary coordinate costs exactly that many increments -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

theorem silent (c : Cursor) (x : Action) (n : ℕ) (h : ∀ u, see u x=.skip) :
    report c (List.replicate n x)=[] := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,report,h,ih]; rfl

theorem move_x (c : Cursor) (n : ℕ) :
    scan c (List.replicate n .incX)={c with x:=c.x+n} := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,scan,ih,advance]
    simp [Nat.add_right_comm]
    omega

theorem move_y (c : Cursor) (n : ℕ) :
    scan c (List.replicate n .incY)={c with y:=c.y+n} := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,scan,ih,advance]
    simp [Nat.add_right_comm]
    omega

theorem move_z (c : Cursor) (n : ℕ) :
    scan c (List.replicate n .incZ)={c with z:=c.z+n} := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,scan,ih,advance]
    simp [Nat.add_right_comm]
    omega

theorem move_h (c : Cursor) (n : ℕ) :
    scan c (List.replicate n .halve)={c with halves:=c.halves+n} := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,scan,ih,advance]
    simp [Nat.add_right_comm]
    omega

end BoundaryDomains.Counter
