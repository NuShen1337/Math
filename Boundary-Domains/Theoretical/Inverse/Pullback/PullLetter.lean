import Theoretical.Inverse.Pullback.TimeCommute
import Theoretical.Inverse.Pullback.PullWord

/-! # Intertwining a register with the pullback along one column -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

theorem intertwine {f g : Bool → R} {i : Bool}
    (row : ∀ j, D.Close r (f i*star (f j)+g i*star (g j)) (slot R i j))
    (mix : ∀ j, D.rk (star (g j)*X*f j) ≤ x+2*r) :
    D.Close (2*x+6*r) (X*f i) (f i*pull f X) := by
  have h (j : Bool) : D.Close (r+(x+2*r)) (slot R i j*X*f j)
      (f i*(star (f j)*X*f j)) := by
    have h₁ := (((row j).symm.right X).right (f j))
    have h₂ := (Scale.of_zero (mix j)).left (g i)
    simp only [add_mul,mul_assoc,mul_zero] at h₁ h₂ ⊢
    apply h₁.trans
    simpa only [add_zero,zero_add] using
      (D.near (f i*(star (f j)*(X*f j))) le_rfl).add h₂
  have he := ((h false).add (h true)).weak (by linarith : _ ≤ 2*x+6*r)
  rw [pull,mul_add]
  cases i <;> simpa [slot] using he

variable [Algebra ℂ R] {W : Split R}

theorem Law.head_step (h : Law D s r W) (hx : D.Close x (W.H*X) (X*W.H)) (i : Bool) :
    D.Close (2*x+6*r) (X*W.head i) (W.head i*pull W.head X) :=
  intertwine (h.row i) (fun j => h.left_mix hx j j)

theorem Law.tail_step (h : Law D s r W) (hx : D.Close x (W.H*X) (X*W.H)) (i : Bool) :
    D.Close (2*x+6*r) (X*W.tail i) (W.tail i*pull W.tail X) := by
  refine intertwine (g:=W.head) (fun j => ?_) (fun j => h.right_mix hx j j)
  rw [add_comm]
  exact h.row i j

end BoundaryDomains.Controller
