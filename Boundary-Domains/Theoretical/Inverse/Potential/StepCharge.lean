import Theoretical.Inverse.Potential.PotentialSlope
import Theoretical.Inverse.Advance.StepRatio
import Theoretical.Inverse.Advance.LocalExcess

/-! # Paying the two error terms with bounded decrements -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem second_payment (j : ℕ) :
    (100/93:ℝ)*((17/10:ℝ)*L.b^2*(L.orderAt j*L.ratio (L.orderAt j)^2)) ≤
      (6/5:ℝ)*L.b*(L.potential ((L.orderAt j)^L.δ) -
        L.potential ((L.orderAt (j+1))^L.δ)) := by
  have hh := L.potential_drop j
  rw [c] at hh
  linarith only [mul_le_mul_of_nonneg_left hh L.b_pos.le,
    mul_nonneg (L.order_closed j).1 (sq_nonneg (L.b*L.ratio (L.orderAt j)))]

theorem charge_nonneg (j : ℕ) : 0 ≤ L.charge j :=
  mul_nonneg (by norm_num) (L.advance_pos (L.order_closed j))

theorem charge_bound (j : ℕ) :
    L.charge j ≤ (7/10:ℝ)*(L.orderAt j-L.orderAt (j+1)) +
      (6/5:ℝ)*L.b*(L.potential ((L.orderAt j)^L.δ) -
        L.potential ((L.orderAt (j+1))^L.δ)) := by
  rw [charge,advance,mul_add]
  exact add_le_add (L.first_payment j) (L.second_payment j)

theorem charged_error (j : ℕ) :
    L.stepAt j * L.advance (L.orderAt j) ≤ L.charge j*L.stepAt (j+1) := by
  rw [charge]
  linarith only [mul_le_mul_of_nonneg_right (L.step_ratio_cost j)
    (L.advance_pos (L.order_closed j))]

end BoundaryDomains.Clock.Curve
