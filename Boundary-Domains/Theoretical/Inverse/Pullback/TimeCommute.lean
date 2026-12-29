import Theoretical.Inverse.Pullback.TimeMix

/-! # Propagating clock commutators under one shift -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

variable [Algebra ℂ R] {W : Split R}

theorem Law.tail_commute (h : Law D s r W) (hx : D.Close x (W.H*X) (X*W.H)) (i : Bool) :
    D.Close (x+2*r) (W.H*(star (W.tail i)*X*W.tail i))
      (star (W.tail i)*X*W.tail i*W.H) := by
  apply h.cancel
  have h₁ := (((h.advance_left i).symm.right X).right (W.tail i))
  have h₂ := (hx.left (star (W.tail i))).right (W.tail i)
  have h₃ := (h.advance i).left (star (W.tail i)*X)
  simp only [smul_mul_assoc,mul_smul_comm,mul_assoc] at h₁ h₂ h₃ ⊢
  exact ((h₁.trans h₂).trans h₃).weak (by linarith)

theorem Law.pull_commute (h : Law D s r W) (hx : D.Close x (W.H*X) (X*W.H)) :
    D.Close (2*x+4*r) (W.H*pull W.tail X) (pull W.tail X*W.H) := by
  rw [pull,mul_add,add_mul]
  exact ((h.tail_commute hx false).add (h.tail_commute hx true)).weak (by linarith)

end BoundaryDomains.Controller
