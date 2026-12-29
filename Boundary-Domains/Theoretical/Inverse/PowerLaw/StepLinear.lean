import Theoretical.Inverse.PowerLaw.ClockSpeed
import Statement.Inverse.Interpolation.InterpolateData

/-! # The order, step and step-difference estimates with fixed coefficients -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem m_product : L.m*(1-L.δ) = 1 :=
  inv_mul_cancel₀ (sub_pos.mpr L.delta_lt).ne'

theorem amplitude_inverse (j : ℕ) : (L.amplitude j)^(-L.m) = L.orderAt j := by
  rw [amplitude,← Real.rpow_mul (L.order_closed j).1,
    show (L.δ-1)*(-L.m) = 1 by linarith [L.m_product],Real.rpow_one]

theorem site_rates (j : ℕ) :
    L.floorCoeff*L.costScale j ≤ L.orderAt j ∧ L.orderAt j ≤ L.ceiling*L.costScale j := by
  obtain ⟨hl,hu⟩ := L.amplitude_linear j
  have hp := mul_pos L.floor_pos (show (0:ℝ)<1+j by positivity)
  have hm := neg_nonpos.mpr L.m_positive.le
  have he := Real.rpow_le_rpow_of_nonpos hp hl hm
  have he' := Real.rpow_le_rpow_of_nonpos (hp.trans_le hl) hu hm
  rw [Real.mul_rpow L.floor_pos.le (by positivity),L.amplitude_inverse] at he
  rw [Real.mul_rpow L.roof_pos.le (by positivity),L.amplitude_inverse] at he'
  exact ⟨he',he⟩

theorem ceiling_pos : 0 < L.ceiling :=
  Real.rpow_pos_of_pos L.floor_pos _

theorem floorCoeff_pos : 0 < L.floorCoeff :=
  Real.rpow_pos_of_pos L.roof_pos _

theorem cost_pos (j : ℕ) : 0 < L.costScale j :=
  Real.rpow_pos_of_pos (by positivity : (0:ℝ) < 1+j) _

theorem step_rates (j : ℕ) :
    L.c*L.floorCoeff*L.costScale j ≤ L.stepAt j ∧
      L.stepAt j ≤ L.c*L.ceiling*L.costScale j := by
  obtain ⟨hl,hu⟩ := L.site_rates j
  rw [stepAt,mul_assoc,mul_assoc L.c L.ceiling]
  exact ⟨mul_le_mul_of_nonneg_left hl L.c_pos.le,mul_le_mul_of_nonneg_left hu L.c_pos.le⟩

theorem factor_rate (j : ℕ) :
    L.gapFactor (L.orderAt j) ≤ L.ceiling^(2-L.δ)*L.depthCost j := by
  refine (L.factor_mono (L.order_closed j).1 (L.site_rates j).2).trans_eq ?_
  rw [gapFactor,Real.mul_rpow L.ceiling_pos.le (L.cost_pos j).le,costScale,
    ← Real.rpow_mul (by positivity : (0:ℝ) ≤ 1+j),
    show -L.m*(2-L.δ) = -(L.m+1) by linarith [L.m_product]]
  rfl

theorem variation_rate (j : ℕ) :
    L.stepAt j - L.stepAt (j+1) ≤ L.changeBound * L.depthCost j := by
  rw [stepAt,stepAt,← mul_sub,changeBound,div_mul_eq_mul_div,div_mul_eq_mul_div,
    le_div_iff₀ L.a_pos]
  linarith only [mul_le_mul_of_nonneg_left (L.step_shrink j) L.c_pos.le,
    mul_le_mul_of_nonneg_left (L.factor_rate j) (mul_nonneg L.c_pos.le
      (mul_nonneg L.gamma_pos.le L.c_pos.le))]

end BoundaryDomains.Clock.Curve
