import Theoretical.Inverse.Pullback.PullMany
import Theoretical.Inverse.Pullback.PullProduct

/-! # Iteration of the unit and the product estimates -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

theorem growth_one (t : ℕ) : 1 ≤ growth t :=
  one_le_pow₀ (by norm_num : (1:ℝ) ≤ 8)

theorem growth_step (t : ℕ) : growth (t+1)=8*growth t := by
  rw [growth,growth,pow_succ']

theorem growth_two (t : ℕ) : (2:ℝ)^(t+1) ≤ 2*growth t := by
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)

variable [Algebra ℂ R] {W : Split R}

theorem Law.read_one (h : Law D s r W) (t : ℕ) :
    D.Close (growth t*r) (readAt W t 1) 1 := by
  induction t with
  | zero => rw [growth,pow_zero,one_mul]; exact h.first
  | succ t ih =>
    rw [read_step,growth_step]
    apply ((read_close W t h.second).trans ih).weak
    linarith only [mul_le_mul_of_nonneg_right (growth_two t) h.cost,
      mul_nonneg (zero_le_one.trans (growth_one t)) h.cost]

theorem Law.read_mul (h : Law D s r W) (t : ℕ) (A : R)
    (hx : D.Close x (W.H*X) (X*W.H)) :
    D.Close (16*growth t*(x+r)) (readAt W t (A*X)) (readAt W t A*readAt W t X) := by
  have he : 0 ≤ x := (D.rank_nonneg _).trans hx
  induction t generalizing A X x with
  | zero =>
    rw [growth,pow_zero]
    exact (h.head_mul A hx).weak (by linarith [h.cost])
  | succ t ih =>
    rw [read_step,read_step,read_step,growth_step]
    have hv := ih (pull W.tail A) (h.pull_commute hx) (by linarith [h.cost])
    apply ((read_close W t (h.tail_mul A hx)).trans hv).weak
    have hz := zero_le_one.trans (growth_one t)
    linarith only [mul_le_mul_of_nonneg_right (growth_two t)
      (show 0 ≤ 4*x+12*r by linarith [h.cost]),mul_nonneg hz he,mul_nonneg hz h.cost]

end BoundaryDomains.Controller
