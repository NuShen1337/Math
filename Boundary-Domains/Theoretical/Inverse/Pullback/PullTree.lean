import Theoretical.Inverse.Pullback.PullScalar

/-! # Evaluating an expression before or after a finite number of shifts -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

variable [Algebra ℂ R] {W : Split R}

open RankRing

theorem Law.read_tree (h : Law D s r W) {f : V → R}
    (hf : ∀ v, D.Close r (W.H*f v) (f v*W.H)) (t : ℕ) (e : Expr V) :
    D.Close (expense e*growth t*r) (readAt W t (value f e))
      (value (fun v => readAt W t (f v)) e) := by
  have hr := h.cost
  have ht := zero_le_one.trans (growth_one t)
  induction e with
  | var v => exact D.near _ (by positivity)
  | const q =>
    simp only [expense,Nat.cast_one,one_mul,value,ringValue,Algebra.algebraMap_eq_smul_one,
      read_scale]
    exact (h.read_one t).scale _
  | add e g he hg =>
    rw [expense,Nat.cast_add,add_mul,add_mul]
    change D.Close _ (readAt W t (value f e + value f g)) _
    rw [read_add]
    exact he.add hg
  | mul e g he hg =>
    have hu := h.read_mul t (value f e) (h.expression_commute hf g)
    exact (hu.trans (he.mul hg)).weak (by rw [expense]; push_cast; exact le_of_eq (by ring))
  | adj e he =>
    change D.Close _ (readAt W t (star (value f e))) _
    rw [read_adj]
    exact he.adj

theorem Law.read_test (h : Law D s r W) {f : V → R}
    (hf : ∀ v, D.Close r (W.H*f v) (f v*W.H)) (t : ℕ) (e : Expr V)
    (he : D.rk (value f e) ≤ r) :
    D.rk (value (fun v => readAt W t (f v)) e) ≤ (expense e+2)*growth t*r := by
  have hx := read_close W t (Scale.of_zero he)
  rw [read_nil] at hx
  exact ((h.read_tree hf t e).symm.trans hx).zero.trans
    (by linarith only [mul_le_mul_of_nonneg_right (growth_two t) h.cost])

end BoundaryDomains.Controller
