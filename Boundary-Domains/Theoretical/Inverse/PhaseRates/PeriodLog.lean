import Theoretical.Inverse.PhaseRates.PrimeLoss
import Theoretical.Inverse.Grassmann.GrassBounds

/-! # One budget for all products of short-period orders -/

noncomputable section
namespace BoundaryDomains.Phase

open Finset Filter Topology Real RootTable
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n k d : ℕ} {u t : ℝ}

variable [Fact p.Prime]

theorem budget_positive (p n : ℕ) [Fact p.Prime] : 0 < budget p n := by
  exact prod_pos fun m hm => pow_pos (Nat.zero_lt_of_lt (size_gt_one
    (pool_coprime hm) (pool_spec.mp hm).2.1.pos)) _

theorem phase_upper (hc : Nat.Coprime p m) (hm : 0 < m) :
    phaseOrder p m ≤ size p m ^ (36*m) := by
  refine (Nat.div_le_self _ _).trans ((Nat.sub_le _ _).trans ?_)
  exact Nat.pow_le_pow_right (Nat.zero_lt_of_lt (size_gt_one hc hm)) (by omega)

theorem within_budget (s : Finset ℕ) (hs : s ⊆ pool p n) (f : ℕ → ℕ)
    (hf : ∀ m ∈ s, f m ≤ size p m ^ (36*m)) : (∏ m ∈ s, f m) ≤ budget p n := by
  refine (prod_le_prod hf).trans (prod_le_prod_of_subset_of_one_le hs ?_)
  intro m hm _
  exact Nat.succ_le_of_lt (pow_pos (Nat.zero_lt_of_lt (size_gt_one
    (pool_coprime hm) (pool_spec.mp hm).2.1.pos)) _)

theorem period_weight (h : m ∈ pool p n) :
    log ((size p m ^ (36*m) : ℕ) : ℝ) ≤ 36 * (n:ℝ)^2 * log (p:ℝ) := by
  have hm := (pool_spec.mp h).1
  have hr := (period_le (pool_coprime h) (pool_spec.mp h).2.1.pos).trans hm
  have hp : 1 < (p:ℝ) := by exact_mod_cast (Fact.out (p := p.Prime) : p.Prime).one_lt
  rw [size,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.log_pos hp).le
  norm_cast
  nlinarith [Nat.mul_le_mul hm hr]

theorem budget_log (p n : ℕ) [Fact p.Prime] :
    log (budget p n : ℝ) ≤ (n.primeCounting:ℝ) * (36 * (n:ℝ)^2 * log (p:ℝ)) := by
  have h (m) (hm : m ∈ pool p n) : ((size p m ^ (36*m) : ℕ) : ℝ) ≠ 0 := by
    have he := size_gt_one (pool_coprime hm) (pool_spec.mp hm).2.1.pos
    exact_mod_cast (pow_pos (Nat.zero_lt_of_lt he) (36*m)).ne'
  rw [budget,Nat.cast_prod,log_prod h]
  refine (sum_le_sum fun m hm => period_weight hm).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hc : (pool p n).card ≤ n.primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact card_le_card (filter_subset _ _)
  have hp := log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast (Fact.out (p := p.Prime) : p.Prime).pos)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

end BoundaryDomains.Phase
