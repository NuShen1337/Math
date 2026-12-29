import Theoretical.Inverse.PhaseRates.PrimeScale
import Theoretical.Inverse.PhaseRates.PeriodLog

/-! # An explicit cubic logarithmic bound for the common budget -/

noncomputable section
namespace BoundaryDomains.Phase

open Finset Filter Topology Real RootTable
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n k d : ℕ} {u t : ℝ}

theorem factor_pos (p : ℕ) [Fact p.Prime] : 0 < factor p := by
  have h₁ := log_pos (by norm_num : (1:ℝ) < 4)
  have h₂ := log_pos (show (1:ℝ) < p by exact_mod_cast (Fact.out (p := p.Prime) : p.Prime).one_lt)
  unfold factor
  positivity

theorem log_comparison {b : ℝ} (hb : 0 ≤ b) (hu : 1 < u)
    (hn : u ≤ n) (hn' : (n:ℝ) ≤ 17*u) :
    (log 4 + 1) * n / log n * (36 * (n:ℝ)^2 * b) ≤
      ((log 4 + 1)*36*17^3*b) * (u^3/log u) := by
  have hv := log_pos hu
  have hw := log_le_log (show 0 < u by linarith) hn
  have h₁ := log_pos (by norm_num : (1:ℝ) < 4)
  calc
    _ = ((log 4 + 1)*36*b)*(n:ℝ)^3/log n := by ring
    _ ≤ ((log 4 + 1)*36*b)*(17*u)^3/log u :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hn' 3) (by positivity)) hv hw
    _ = _ := by ring

theorem bulk_rate (p : ℕ) [Fact p.Prime] :
    ∀ᶠ t : ℝ in 𝓝[>] 0, log (budget p (cutoff t) : ℝ) ≤ factor p * rate t := by
  filter_upwards [cutoff_tends.eventually counting_bound,time_tends.eventually
    (eventually_gt_atTop 1)] with t hc hu
  have hp := log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast (Fact.out (p := p.Prime) : p.Prime).pos)
  obtain ⟨_,hn,hn'⟩ := cutoff_bounds hu
  exact (budget_log p _).trans ((mul_le_mul_of_nonneg_right hc
    (show 0 ≤ 36 * (cutoff t:ℝ)^2 * log (p:ℝ) by positivity)).trans
      (log_comparison hp hu hn hn'))

end BoundaryDomains.Phase
