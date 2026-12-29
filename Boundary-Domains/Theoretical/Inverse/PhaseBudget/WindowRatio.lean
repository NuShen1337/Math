import Theoretical.Inverse.PhaseBudget.PhaseWindowScale

/-! # The exact quotient before taking the budget limit -/

noncomputable section
namespace BoundaryDomains.Phase

open Filter Topology Real Asymptotics
open scoped Classical ENat Matrix Matrix.Norms.L2Operator

variable {V W : Type} [Fintype V] [Fintype W] {E : V → V → Prop} {F : Coeff}
  {q r c C t z u δ : ℝ} {d D a b : ℕ}

theorem log_of_radius (hc : 0 < c) (hD : 1 < log (D:ℝ)) :
    log (logRadius c D) / log (log (D:ℝ)) =
      log c / log (log (D:ℝ)) +
        (1/3:ℝ) * (1 + log (log (log (D:ℝ))) / log (log (D:ℝ))) := by
  have h₁ : 0 < log (D:ℝ) := zero_lt_one.trans hD
  have h₂ := log_pos hD
  rw [logRadius,log_mul hc.ne' (by positivity),log_rpow (by positivity),
    log_mul h₁.ne' h₂.ne']
  field_simp

theorem normalized_rate (hc : 0 < c) (hD : 1 < log (D:ℝ)) :
    rate (budgetWindow c D) / log (D:ℝ) =
      c^3 / (log c / log (log (D:ℝ)) +
        (1/3:ℝ) * (1 + log (log (log (D:ℝ))) / log (log (D:ℝ)))) := by
  have h₁ : 0 < log (D:ℝ) := zero_lt_one.trans hD
  have h₂ := log_pos hD
  rw [rate,radius_identity,← log_of_radius hc hD,div_div_eq_mul_div,div_right_comm]
  congr 1
  rw [logRadius,mul_pow,cubic_root (by positivity)]
  field_simp

end BoundaryDomains.Phase
