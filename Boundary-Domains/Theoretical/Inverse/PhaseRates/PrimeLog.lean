import Statement.Inverse.PhaseRates.RateData

/-! # Uniform logarithmic room after discarding a bounded number of primes -/

noncomputable section
namespace BoundaryDomains.Phase

open Finset Filter Topology Real RootTable
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n k d : ℕ} {u t : ℝ}

theorem prime_log_eq (n : ℕ) :
    Chebyshev.theta n = ∑ m ∈ Nat.primesLE n, log m := by
  rw [Chebyshev.theta,Nat.floor_natCast]
  apply sum_congr _ (fun _ _ => rfl)
  ext i
  simp only [mem_filter,mem_Ioc,Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩⟩

theorem small_log : ∀ᶠ n : ℕ in atTop, log (n:ℝ) ≤ (1/100:ℝ) * √(n:ℝ) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).bound
    (by norm_num : (0:ℝ) < 1/100)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n hn
  rw [← Real.sqrt_eq_rpow,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_eq_abs] at hn
  exact (le_abs_self _).trans hn

theorem theta_room :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)/4 + 8 * log n + log (10*Real.pi) ≤ Chebyshev.theta n := by
  have he : ∀ᶠ n : ℕ in atTop, 20*(1+log (10*Real.pi)) ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [he,small_log,eventually_gt_atTop 0] with n hn hs hp
  have hl : (1:ℝ) ≤ n := by exact_mod_cast hp
  have h₁ : log ((n:ℝ)+1) ≤ 1 + log n := by
    have hc := log_le_log (by positivity) (show (n:ℝ)+1 ≤ 2*n by linarith)
    rw [log_mul (by norm_num) (by positivity)] at hc
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h₂ := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  have h₃ := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg (n:ℝ))
  have h₄ : √(n:ℝ) ≤ n := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)]
  refine le_trans ?_ (Chebyshev.theta_ge n)
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)]

theorem counting_bound : ∀ᶠ n : ℕ in atTop,
    (n.primeCounting:ℝ) ≤ (log 4 + 1) * n / log n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (Chebyshev.eventually_primeCounting_le zero_lt_one)] with n hn
  simpa only [Nat.floor_natCast] using hn

end BoundaryDomains.Phase
