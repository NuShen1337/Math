import Theoretical.Inverse.Pullback.PullConstant
import Statement.Inverse.Pullback.LengthData

/-! # The arithmetic cost also bounds rank changes and commutators -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

variable [Algebra ℂ R] {W : Split R}

open RankRing

theorem perturb {f g : V → R} (h : ∀ v, D.Close x (f v) (g v))
    (hx : 0 ≤ x) (e : Expr V) :
    D.Close (expense e*x) (value f e) (value g e) := by
  induction e with
  | var v => rw [expense,Nat.cast_one,one_mul]; exact h v
  | const q => exact D.near _ (mul_nonneg (by positivity) hx)
  | add e f he hf => rw [expense,Nat.cast_add,add_mul]; exact he.add hf
  | mul e f he hf =>
    rw [expense,Nat.cast_add,Nat.cast_add,add_mul,add_mul]
    exact (he.mul hf).weak (le_add_of_nonneg_right (by positivity))
  | adj e he => exact he.adj

theorem Law.expression_commute (h : Law D s r W) {f : V → R}
    (hf : ∀ v, D.Close r (W.H*f v) (f v*W.H)) (e : Expr V) :
    D.Close (expense e*r) (W.H*value f e) (value f e*W.H) := by
  have hr := h.cost
  induction e with
  | var v => rw [expense,Nat.cast_one,one_mul]; exact hf v
  | const q =>
    rw [value,ringValue,← Algebra.commutes]
    exact D.near _ (by positivity)
  | add e g he hg =>
    change D.Close _ (W.H*(value f e+value f g)) ((value f e+value f g)*W.H)
    rw [mul_add,add_mul,expense,Nat.cast_add,add_mul]
    exact he.add hg
  | mul e g he hg =>
    have h₁ := he.right (value f g)
    have h₂ := hg.left (value f e)
    change D.Close _ (W.H*(value f e*value f g)) (value f e*value f g*W.H)
    rw [expense,Nat.cast_add,Nat.cast_add,add_mul,add_mul]
    simp only [mul_assoc] at h₁ h₂ ⊢
    exact (h₁.trans h₂).weak (le_add_of_nonneg_right (by positivity))
  | adj e he =>
    change D.Close _ (W.H * star (value f e)) (star (value f e) * W.H)
    simpa only [expense,star_mul,h.adj] using he.adj.symm

end BoundaryDomains.Controller
