import Theoretical.Inverse.Interpolation.RampBound
import Theoretical.Inverse.PowerLaw.LevelRates

/-! # Charging a change of slope to the valuation term -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem ramp_weight {k : ℕ} (hk : 0 < k) (j : ℕ) :
    ramp k (j+1) - ramp k j ≤ 4/(1+(k:ℝ)) := by
  refine (ramp_slope hk j).2.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hh : (1:ℝ) ≤ k := by exact_mod_cast hk
  linarith

theorem shift_rate {k : ℕ} (hk : 0 < k) (j : ℕ) (h : k < 2*(j+1)) :
    (ramp k (j+1)-ramp k j)*L.stepAt (j+1) +
      (L.stepAt j-L.stepAt (j+1)) ≤ L.shiftBound*L.depthCost k := by
  obtain ⟨hu,hv⟩ := L.active_rates h
  have hx := (L.step_decreasing (Nat.le_succ j)).trans ((L.step_rates j).2.trans
    (mul_le_mul_of_nonneg_left hu (mul_nonneg L.c_pos.le L.ceiling_pos.le)))
  have hh := mul_le_mul (ramp_weight hk j) hx (L.step_pos _).le (by positivity)
  have hm := (L.variation_rate j).trans
    (mul_le_mul_of_nonneg_left hv L.change_positive.le)
  refine (add_le_add hh hm).trans_eq ?_
  rw [shiftBound,L.depth_eq]
  ring

end BoundaryDomains.Clock.Curve
