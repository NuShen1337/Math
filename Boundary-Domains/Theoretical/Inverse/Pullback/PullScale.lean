import Theoretical.Inverse.Pullback.PullProduct

/-! # Bounds for one step of the discounted clock -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

variable [Algebra ℂ R] {W : Split R}

theorem Law.shift_head (h : Law D s r W) (hx : D.Close x (W.H*X) (X*W.H)) (i : Bool) :
    D.Close (2*x+7*r) (W.H*X*W.head i) (W.head i*pull W.head X) := by
  have h₁ := (h.head_step hx i).left W.H
  have h₂ := (h.start i).right (pull W.head X)
  simp only [mul_assoc] at h₁ h₂ ⊢
  exact (h₁.trans h₂).weak (by linarith)

theorem Law.shift_tail (h : Law D s r W) (hx : D.Close x (W.H*X) (X*W.H)) (i : Bool) :
    D.Close (2*x+7*r) (W.H*X*W.tail i) (W.tail i*((s:ℂ) • (W.H*pull W.tail X))) := by
  have h₁ := (h.tail_step hx i).left W.H
  have h₂ := (h.advance i).right (pull W.tail X)
  simp only [smul_mul_assoc,mul_smul_comm,mul_assoc] at h₁ h₂ ⊢
  exact (h₁.trans h₂).weak (by linarith)

theorem Law.discounted (h : Law D s r W) (hx : Bound D c X) :
    Bound D (4*c) ((s:ℂ) • (W.H*pull W.tail X)) := by
  apply (Bound.scale h.metric (h.size.mul (h.bot.bound h.metric hx)) s).mono h.metric
  have hv : s^2 ≤ 1 := by nlinarith [h.discount,h.small]
  nlinarith [hx.1]

theorem Law.discounted_adjoint (h : Law D s r W) (hx : Bound D c (star X)) :
    Bound D (4*c) (star ((s:ℂ) • (W.H*pull W.tail X))) := by
  rw [h.metric.scalar,star_mul,← pull_adj,h.adj]
  apply (Bound.scale h.metric ((h.bot.bound h.metric hx).mul h.size) s).mono h.metric
  have hv : s^2 ≤ 1 := by nlinarith [h.discount,h.small]
  nlinarith [hx.1]

end BoundaryDomains.Controller
