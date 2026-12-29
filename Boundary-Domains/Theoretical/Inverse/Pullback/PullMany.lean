import Statement.Inverse.Pullback.TimeData
import Theoretical.Inverse.Pullback.PullWord

/-! # Linearity, adjoints and propagation of rank distance -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

variable {W : Split R}

theorem scan_zero (W : Split R) (X : R) : scan W 0 X=X := by rfl

theorem scan_step (W : Split R) (t : ℕ) (X : R) :
    scan W (t+1) X=pull W.tail (scan W t X) :=
  Function.iterate_succ_apply' _ _ _

theorem read_step (W : Split R) (t : ℕ) (X : R) :
    readAt W (t+1) X=readAt W t (pull W.tail X) := by rfl

theorem scan_adj (W : Split R) (t : ℕ) (X : R) :
    scan W t (star X)=star (scan W t X) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [scan_step,scan_step,ih,pull_adj]

theorem read_adj (W : Split R) (t : ℕ) (X : R) :
    readAt W t (star X)=star (readAt W t X) := by
  rw [readAt,readAt,scan_adj,pull_adj]

theorem read_add (W : Split R) (t : ℕ) (X Y : R) :
    readAt W t (X+Y)=readAt W t X+readAt W t Y := by
  induction t generalizing X Y with
  | zero => exact pull_add _ _ _
  | succ t ih => rw [read_step,read_step,read_step,pull_add,ih]

theorem read_scale [Algebra ℂ R] (W : Split R) (t : ℕ) (c : ℂ) (X : R) :
    readAt W t (c • X)=c • readAt W t X := by
  induction t generalizing X with
  | zero => exact pull_scale _ _ _
  | succ t ih => rw [read_step,read_step,pull_scale,ih]

theorem read_nil (W : Split R) (t : ℕ) : readAt W t 0=0 := by
  induction t with
  | zero => exact pull_zero _
  | succ t ih => rw [read_step,pull_zero,ih]

theorem read_neg (W : Split R) (t : ℕ) (X : R) :
    readAt W t (-X) = -readAt W t X := by
  rw [eq_neg_iff_add_eq_zero,← read_add,neg_add_cancel,read_nil]

theorem read_sub (W : Split R) (t : ℕ) (X Y : R) :
    readAt W t (X-Y)=readAt W t X-readAt W t Y := by
  rw [sub_eq_add_neg,read_add,read_neg,sub_eq_add_neg]

theorem read_close (W : Split R) (t : ℕ) (h : D.Close x A B) :
    D.Close (2^(t+1)*x) (readAt W t A) (readAt W t B) := by
  induction t generalizing A B x with
  | zero => rw [pow_one]; exact pull_close W.head h
  | succ t ih =>
    rw [read_step,read_step,pow_succ _ (t+1),mul_assoc]
    exact ih (pull_close _ h)

end BoundaryDomains.Controller
