import Theoretical.Inverse.Discount.DiscountLimit
import Theoretical.Inverse.Pullback.ClockError

/-! # Discounting all rank errors in one finite clock -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program
open scoped Classical

variable {R I J V : Type} [Ring R] [StarRing R]
  {D : Scale R} {A B C H X Y Z P Q : R}
  {a b c s x y z r : ℝ} {i j t n m : ℕ}

variable [Algebra ℂ R] {W : Split R}

theorem Law.clock_bound (h : Law D s r W) (hb : 64 ≤ b) (hg : ratio s*b ≤ 1/2)
    {u : ℕ → ℝ} (hu : UnitStream u)
    (hx : D.Close r (W.H*(1-A)) ((1-A)*W.H))
    (ha : Bound D 4 (1-A)) (ha' : Bound D 4 (star (1-A)))
    (hpay : ∀ t, D.rk (readAt W t A) ≤ u t + b^(t+1)*r) :
    debit s u ≤ energy D (W.H*(1-A)) + (b+4000)*r := by
  apply limit_charge (E:=fun t => energy D (W.H*scan W t (1-A))) h.discount h.small
    h.cost (by linarith) (by linarith) hg hu (fun _ => h.metric.pos _)
  intro t
  have he := hpay t
  rw [pow_succ] at he
  linarith only [h.clock_step t hx ha ha',he,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hb t) h.cost]

end BoundaryDomains.Controller
