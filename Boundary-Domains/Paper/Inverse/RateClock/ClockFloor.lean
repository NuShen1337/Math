import Theoretical.Inverse.RateLaw.DepthPower
import Theoretical.Inverse.RateLaw.LowerGauge

/-! # Every zero-price order has the asserted lower bound -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {A B : Square d} {V J W : Type}

theorem clock_floor (u : Bool) (hh : 0 < h) (hp : 0 < p) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (F : Coeff) (d : ℕ), 0 < d →
      price F (list u h p) d t = 0 → size u (h/p:ℝ) t ≤ A*d := by
  let c : ℝ := 4*(2*h+1)
  have hc : 1 ≤ c := by unfold c; linarith [Nat.cast_nonneg (α:=ℝ) h]
  have ha : 0 < c+3 := by linarith
  refine ⟨(c+3)^((h:ℝ)/p),by positivity,?_⟩
  filter_upwards [Joint.positive,gauge_large u] with t ht hg
  intro F d hd he
  have hv := path_error u hh hp hd ht.le he
  rw [error,← mul_assoc] at hv
  have hu := gauge_limit u hp ht hc hv
  have hs := Real.rpow_le_rpow (zero_le_one.trans hg) hu (show 0 ≤ (h:ℝ)/p by positivity)
  rw [Real.mul_rpow ha.le (by positivity),depth_power hp] at hs
  refine hs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact_mod_cast Nat.pow_log_le_self (radix h) hd.ne'

end BoundaryDomains.Rates
