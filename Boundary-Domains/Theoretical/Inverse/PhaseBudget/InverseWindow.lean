import Theoretical.Inverse.PhaseBudget.WindowLimits

/-! # For every sufficiently small positive constant the witness fits below the budget -/

noncomputable section
namespace BoundaryDomains.Phase

open Filter Topology Real Asymptotics
open scoped Classical ENat Matrix Matrix.Norms.L2Operator

variable {V W : Type} [Fintype V] [Fintype W] {E : V → V → Prop} {F : Coeff}
  {q r c C t z u δ : ℝ} {d D a b : ℕ}

theorem inverse_window (hc : 0 < c) (hK : 3*c^3*C < 1) :
    ∀ᶠ D : ℕ in atTop, C * rate (budgetWindow c D) < log (D:ℝ) := by
  have hs := (rate_quotient hc).mul_const C
  filter_upwards [budget_log_tends.eventually (eventually_gt_atTop 0),hs.eventually
    (gt_mem_nhds hK)] with D hD h
  rw [div_mul_eq_mul_div,mul_comm _ C,div_lt_iff₀ hD,one_mul] at h
  exact h

theorem inverse_coefficient (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ u, 0 < u → u ≤ c → 3*u^3*C < 1 := by
  refine ⟨(1/(6*C))^(1/3:ℝ),by positivity,fun u hu hc => ?_⟩
  have h := pow_le_pow_left₀ hu.le hc 3
  rw [cubic_root (by positivity)] at h
  have ht := (le_div_iff₀ (by positivity : 0 < 6*C)).mp h
  nlinarith

end BoundaryDomains.Phase
