import Theoretical.Inverse.Pullback.TimeInverse

/-! # The two columns have small mixed terms on every commuting register -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

variable [Algebra ℂ R] {W : Split R}

theorem Law.start_left (h : Law D s r W) (i : Bool) :
    D.Close r (star (W.head i)*W.H) (star (W.head i)) := by
  simpa only [star_mul,h.adj] using (h.start i).adj

theorem Law.advance_left (h : Law D s r W) (i : Bool) :
    D.Close r (star (W.tail i)*W.H) ((s:ℂ) • (W.H*star (W.tail i))) := by
  simpa only [star_mul,h.adj,h.metric.scalar] using (h.advance i).adj

theorem Law.left_mix (h : Law D s r W) (hx : D.Close x (W.H*X) (X*W.H)) (i j : Bool) :
    D.rk (star (W.tail i)*X*W.head j) ≤ x+2*r := by
  apply h.remove
  have h₁ := (h.start j).symm.left (star (W.tail i)*X)
  have h₂ := (hx.symm.left (star (W.tail i))).right (W.head j)
  have h₃ := ((h.advance_left i).right X).right (W.head j)
  simp only [smul_mul_assoc,mul_assoc] at h₁ h₂ h₃ ⊢
  exact ((h₁.trans h₂).trans h₃).weak (by linarith)

theorem Law.right_mix (h : Law D s r W) (hx : D.Close x (W.H*X) (X*W.H)) (i j : Bool) :
    D.rk (star (W.head i)*X*W.tail j) ≤ x+2*r := by
  have he : D.Close x (W.H*star X) (star X*W.H) := by
    simpa only [star_mul,h.adj] using hx.adj.symm
  rw [← D.rank_star,star_mul,star_mul,star_star,← mul_assoc]
  exact h.left_mix he j i

end BoundaryDomains.Controller
