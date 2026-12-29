import Theoretical.Inverse.Pullback.PullMany
import Theoretical.Inverse.Pullback.TimeCommute

/-! # Cost growth of a single iterated register -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

variable [Algebra ℂ R] {W : Split R}

theorem Law.scan_comm (h : Law D s r W) (hx : D.Close r (W.H*X) (X*W.H)) (t : ℕ) :
    D.Close (growth t*r) (W.H*scan W t X) (scan W t X*W.H) := by
  induction t with
  | zero => rw [growth,pow_zero,one_mul]; exact hx
  | succ t ih =>
    rw [scan_step,growth,pow_succ]
    apply (h.pull_commute ih).weak
    have ht : 1 ≤ growth t := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 8)
    unfold growth at ht ⊢
    linarith only [h.cost,mul_le_mul_of_nonneg_right ht h.cost]

theorem Law.scan_size (h : Law D s r W) (hx : Bound D 4 X) (t : ℕ) :
    Bound D (4*growth t) (scan W t X) := by
  induction t with
  | zero => rw [growth,pow_zero,mul_one]; exact hx
  | succ t ih =>
    rw [scan_step,growth,pow_succ]
    apply (h.bot.bound h.metric ih).mono h.metric
    unfold growth
    linarith [show 0 ≤ (8:ℝ)^t by positivity]

end BoundaryDomains.Controller
