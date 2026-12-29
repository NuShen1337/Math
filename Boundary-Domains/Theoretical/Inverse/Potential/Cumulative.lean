import Theoretical.Inverse.Potential.StepCharge

/-! # The bounded sum of all fractional advances -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem lead_zero : L.lead 0 = 0 := by simp [lead]

theorem lead_next (j : ℕ) : L.lead (j+1) = L.lead j + L.charge j :=
  sum_range_succ _ _

theorem lead_total (j : ℕ) :
    L.lead j ≤ (7/10:ℝ)*(L.orderAt 0-L.orderAt j) +
      (6/5:ℝ)*L.b*(L.potential ((L.orderAt 0)^L.δ)-L.potential ((L.orderAt j)^L.δ)) := by
  induction j with
  | zero => simp [lead_zero]
  | succ j ih =>
    rw [lead_next]
    linarith only [ih,L.charge_bound j]

theorem lead_bounds (j : ℕ) : 0 ≤ L.lead j ∧ L.lead j ≤ 4/5 := by
  refine ⟨sum_nonneg fun i _ => L.charge_nonneg i,?_⟩
  have hl := (L.potential_interval (L.fraction_interval j)).1
  have hu := (L.potential_interval (L.fraction_interval 0)).2
  have hh := mul_le_mul_of_nonneg_left (show L.potential ((L.orderAt 0)^L.δ) -
    L.potential ((L.orderAt j)^L.δ) ≤ 2*L.γ by linarith) L.b_pos.le
  linarith only [L.lead_total j,(L.order_mem 0).2,(L.order_closed j).1,hh,L.b_gamma]

end BoundaryDomains.Clock.Curve
