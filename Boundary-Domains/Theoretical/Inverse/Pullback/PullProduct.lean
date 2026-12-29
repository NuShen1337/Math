import Theoretical.Inverse.Pullback.PullLetter

/-! # Multiplication costs only one commutator -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

theorem pull_mul {f : Bool → R} (A : R)
    (h : ∀ i, D.Close a (X*f i) (f i*pull f X)) :
    D.Close (2*a) (pull f (A*X)) (pull f A*pull f X) := by
  have he (i) := (h i).left (star (f i)*A)
  simpa only [pull,add_mul,mul_assoc,two_mul] using (he false).add (he true)

variable [Algebra ℂ R] {W : Split R}

theorem Law.head_mul (h : Law D s r W) (A : R) (hx : D.Close x (W.H*X) (X*W.H)) :
    D.Close (4*x+12*r) (pull W.head (A*X)) (pull W.head A*pull W.head X) :=
  (pull_mul A (h.head_step hx)).weak (by linarith)

theorem Law.tail_mul (h : Law D s r W) (A : R) (hx : D.Close x (W.H*X) (X*W.H)) :
    D.Close (4*x+12*r) (pull W.tail (A*X)) (pull W.tail A*pull W.tail X) :=
  (pull_mul A (h.tail_step hx)).weak (by linarith)

end BoundaryDomains.Controller
