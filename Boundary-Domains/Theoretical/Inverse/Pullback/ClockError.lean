import Theoretical.Inverse.Pullback.ClockPropagation
import Theoretical.Inverse.Pullback.PullConstant
import Theoretical.Inverse.Pullback.PullTrace

/-! # The time-t error is bounded by a universal exponential -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

variable [Algebra ℂ R] {W : Split R}

theorem Law.deficit (h : Law D s r W) (t : ℕ) (X : R) :
    1-D.rk (readAt W t X) - growth t*r ≤ energy D (readAt W t (1-X)) := by
  have hv := (h.read_one t).symm.right (1:R)
  rw [one_mul,mul_one] at hv
  have hh := D.rank_diff (1-readAt W t (1-X)) (readAt W t X)
  rw [read_sub,sub_sub_eq_add_sub,add_sub_right_comm,add_sub_cancel_right] at hh
  have hx := h.metric.missing (1-readAt W t (1-X))
  rw [sub_sub_cancel] at hx
  unfold Scale.Close at hv
  rw [read_sub] at hx ⊢
  rw [sub_sub_eq_add_sub,add_sub_right_comm] at hx
  linarith

theorem Law.clock_step (h : Law D s r W) (t : ℕ)
    (hx : D.Close r (W.H*(1-A)) ((1-A)*W.H))
    (hu : Bound D 4 (1-A)) (hv : Bound D 4 (star (1-A))) :
    1-D.rk (readAt W t A) + s^2*energy D (W.H*scan W (t+1) (1-A)) ≤
      2*energy D (W.H*scan W t (1-A)) + 4000*64^t*r := by
  have ht := growth_one t
  have ha := h.scan_size hv t
  rw [scan_adj] at ha
  have he := h.energy_step (h.scan_comm hx t) (h.scan_size hu t) ha (by linarith)
  rw [scan_step,show (64:ℝ)^t=growth t^2 by
    rw [growth,← pow_mul,mul_comm,pow_mul]; norm_num]
  have hm := h.deficit t A
  change _ ≤ energy D (pull W.head (scan W t (1-A))) at hm
  have hy : growth t ≤ growth t^2 := by nlinarith
  linarith only [he,hm,mul_le_mul_of_nonneg_right hy h.cost,mul_nonneg (sq_nonneg (growth t)) h.cost]

end BoundaryDomains.Controller
