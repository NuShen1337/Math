import Theoretical.Inverse.PhaseRates.PrimeLoss
import Theoretical.Inverse.PhaseRates.PrimeLog

/-! # A logarithmic cutoff with room to omit any two further primes -/

noncomputable section
namespace BoundaryDomains.Phase

open Finset Filter Topology Real RootTable
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n k d : ℕ} {u t : ℝ}

theorem time_tends : Tendsto (fun t : ℝ => log (1/t)) (𝓝[>] 0) atTop := by
  simp only [one_div]
  exact tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

theorem cutoff_tends : Tendsto cutoff (𝓝[>] 0) atTop := by
  exact tendsto_nat_ceil_atTop.comp
    (time_tends.const_mul_atTop (by norm_num : (0:ℝ) < 16))

theorem cutoff_bounds (hu : 1 < log (1/t)) :
    1 < (cutoff t:ℝ) ∧ log (1/t) ≤ cutoff t ∧ (cutoff t:ℝ) ≤ 17*log (1/t) := by
  have h₁ : 16*log (1/t) ≤ cutoff t := Nat.le_ceil _
  have h₂ : (cutoff t:ℝ) < 16*log (1/t)+1 := Nat.ceil_lt_add_one (by linarith)
  exact ⟨by linarith,by linarith,by linarith⟩

theorem remaining_positive (p n : ℕ) (D : Finset ℕ) :
    0 < ∏ m ∈ pool p n \ D, m := by
  exact prod_pos fun m hm => (pool_spec.mp (mem_sdiff.mp hm).1).2.1.pos

theorem scaled_error (p : ℕ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ D : Finset ℕ, D.card ≤ 2 →
      10*Real.pi/((↑(∏ m ∈ pool p (cutoff t) \ D, m) : ℝ)) ≤ t := by
  filter_upwards [cutoff_tends.eventually theta_room,cutoff_tends.eventually
    (eventually_gt_atTop 0),time_tends.eventually (eventually_gt_atTop 1),
    self_mem_nhdsWithin] with t hθ hn hu ht
  change 0 < t at ht
  intro D hd
  let M := ∏ m ∈ pool p (cutoff t) \ D, m
  have hp : (0:ℝ) < M := by exact_mod_cast remaining_positive p (cutoff t) D
  rw [div_le_iff₀ hp,mul_comm t,← div_le_iff₀ ht,← log_le_log_iff (by positivity) hp,
    show 10*Real.pi/t = 10*Real.pi*(1/t) by ring,log_mul (by positivity) (by positivity)]
  have hh := log_remaining p _ hn D hd
  rw [prime_log_eq] at hθ
  have h₀ : 16*log (1/t) ≤ cutoff t := Nat.le_ceil _
  change log (10*Real.pi) + log (1/t) ≤ log (↑M)
  unfold M
  linarith

end BoundaryDomains.Phase
