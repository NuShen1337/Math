import Statement.Inverse.PhaseRates.RateData
import Theoretical.Inverse.JointCosts.CostScale

/-! # The conductor cost is smaller than every positive inverse power -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock
open scoped Classical

variable {V J W U : Type} [Fintype V] [Fintype W] [Fintype U] [Fintype J]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k Q : ℕ}

theorem log_cube (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, 1 + b * (log x ^ 3 / log (log x)) ≤ x^a := by
  have hc : 0 < 1/(2*b) := by positivity
  have hh := (isLittleO_log_rpow_rpow_atTop (3:ℝ) ha).bound hc
  filter_upwards [hh,tendsto_log_atTop.eventually (tendsto_log_atTop.eventually
    (eventually_ge_atTop 1)),tendsto_log_atTop.eventually (eventually_ge_atTop 0),
    (tendsto_rpow_atTop ha).eventually (eventually_ge_atTop 2),
    eventually_gt_atTop 0] with x h hx hy he hx'
  change ‖log x ^ (3:ℝ)‖ ≤ 1/(2*b)*‖x^a‖ at h
  rw [Real.rpow_ofNat,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h
  have hl := div_le_self (pow_nonneg hy 3) hx
  linarith only [h,he,mul_le_mul_of_nonneg_left hl hb.le]

theorem phase_cost (L : Curve) (hb : 0 < b) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 1 + b*Phase.rate t ≤ t^(-exponent L.p L.q) := by
  have h := log_cube (exponent_bounds L.hq L.hp).1 hb
  filter_upwards [positive,tendsto_inv_nhdsGT_zero.eventually h] with t ht h₁
  simpa only [Phase.rate,one_div,Real.inv_rpow ht.le,Real.rpow_neg ht.le] using h₁

end BoundaryDomains.Joint
