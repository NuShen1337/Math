import Statement.Inverse.PhaseBudget.BudgetWindow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Uniform additive constants after a second logarithm -/

noncomputable section
namespace BoundaryDomains.Joint

open Filter Topology Real Asymptotics
open scoped Classical ENat

variable {z c C α β : ℝ} {d : ℕ}

theorem inverse_log_power (hz : 0 < z) (α : ℝ) :
    log (z^(-α)) = α*log (1/z) := by
  rw [log_rpow hz,one_div,log_inv,neg_mul,mul_neg]

theorem nested_bounds (hc : 0 < c) (hC : 0 < C) (ha : 0 ≤ α)
    (hz : 0 < z) (ht : z ≤ 1) (hd : 0 < d)
    (hl : c*z^(-α) ≤ log d) (hu : log d ≤ C*z^(-α)) :
    log c + α*log (1/z) ≤ log (log (exp 1 + d)) ∧
    log (log (exp 1 + d)) ≤ log (C + log (exp 1+1)) + α*log (1/z) := by
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hl' := hl.trans (log_le_log (by positivity) (le_add_of_nonneg_left (exp_pos 1).le))
  have h1 : 1 ≤ z^(-α) := by
    rw [rpow_neg hz.le,one_le_inv₀ (by positivity)]
    exact rpow_le_one hz.le ht ha
  have hs : 0 < log (exp 1+1) := log_pos (by linarith [exp_pos 1])
  have hb : exp 1 + (d:ℝ) ≤ (exp 1+1)*d := by
    linarith [mul_le_mul_of_nonneg_left hd' (exp_pos 1).le]
  have hh := log_le_log (by positivity) hb
  rw [log_mul (by positivity) (by positivity)] at hh
  have hu' : log (exp 1+d) ≤ (C + log (exp 1+1))*z^(-α) := by
    linarith [mul_le_mul_of_nonneg_left h1 hs.le]
  have hp := log_le_log (by positivity) hl'
  have hq := log_le_log ((by positivity : 0 < c*z^(-α)).trans_le hl') hu'
  rw [log_mul hc.ne' (by positivity),inverse_log_power hz] at hp
  rw [log_mul (by positivity) (by positivity),inverse_log_power hz] at hq
  exact ⟨hp,hq⟩

end BoundaryDomains.Joint
