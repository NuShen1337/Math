import Theoretical.Inverse.PhaseRates.PeriodLog
import Theoretical.Inverse.PrimeBounds.PrimeThreshold

/-! # Monotonicity and the numerical square of the order budget -/

noncomputable section
namespace BoundaryDomains.Phase

open Finset Filter Topology
open scoped Classical ComplexOrder

open Real RootTable

variable {p m n k L : ℕ} {t : ℝ}

theorem budget_mono (p : ℕ) [Fact p.Prime] {n L : ℕ} (hn : n ≤ L) :
    budget p n ≤ budget p L := by
  refine within_budget (pool p n) ?_ _ (fun m _ => le_rfl)
  intro m hm
  obtain ⟨h,h'⟩ := pool_spec.mp hm
  exact pool_spec.mpr ⟨h.trans hn,h'⟩

theorem square_log_bound (p : ℕ) [Fact p.Prime] (hu : 1 < log (1/t))
    (hc : cutoff t ≤ L) (hL : (L:ℝ) ≤ 32*log (1/t)) (h₄ : (L.primeCounting:ℝ) ≤ 4*L/log L) :
    log ((budget p L^2:ℕ):ℝ) ≤ (288*32^3*log p)*rate t := by
  have hl : log (1/t) ≤ (L:ℝ) :=
    (show 16*log (1/t) ≤ (L:ℝ) from Nat.ceil_le.mp hc).trans' (by linarith)
  have hp := log_natCast_nonneg p
  have h₁ := (budget_log p L).trans (mul_le_mul_of_nonneg_right h₄
    (by positivity : 0 ≤ 36*(L:ℝ)^2*log p))
  have hv := log_pos hu
  have hw := log_le_log (show 0 < log (1/t) by linarith) hl
  rw [Nat.cast_pow,log_pow,Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  calc
    _ = (288*log p)*(L:ℝ)^3/log L := by ring
    _ ≤ (288*log p)*(32*log (1/t))^3/log (log (1/t)) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hL 3) (by positivity)) hv hw
    _ = _ := by unfold rate; ring

end BoundaryDomains.Phase
