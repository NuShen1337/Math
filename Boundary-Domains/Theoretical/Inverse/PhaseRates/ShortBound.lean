import Theoretical.Inverse.PhaseRates.BulkLog

/-! # Bounds that hold simultaneously for all retained sets of periods -/

noncomputable section
namespace BoundaryDomains.Phase

open Finset Filter Topology Real RootTable
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n k d : ℕ} {u t : ℝ}

theorem order_log (p : ℕ) [Fact p.Prime] :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ d : ℕ, 0 < d → d ≤ budget p (cutoff t) →
      log (d:ℝ) ≤ factor p * rate t := by
  filter_upwards [bulk_rate p] with t h
  intro d hd he
  exact (log_le_log (by exact_mod_cast hd) (by exact_mod_cast he)).trans h

theorem period_product_le (p n : ℕ) [Fact p.Prime] (D : Finset ℕ) :
    (∏ m ∈ pool p n \ D, phaseOrder p m) ≤ budget p n := by
  apply within_budget _ sdiff_subset
  intro m hm
  have h := (mem_sdiff.mp hm).1
  exact phase_upper (pool_coprime h) (pool_spec.mp h).2.1.pos

theorem budget_square_rate (p : ℕ) [Fact p.Prime] :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      log ((budget p (cutoff t)^2 : ℕ) : ℝ) ≤ (2*factor p) * rate t := by
  filter_upwards [bulk_rate p] with t h
  rw [Nat.cast_pow,log_pow,Nat.cast_ofNat,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

end BoundaryDomains.Phase
