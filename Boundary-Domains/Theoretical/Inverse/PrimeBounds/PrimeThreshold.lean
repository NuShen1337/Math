import Theoretical.Inverse.PrimeBounds.HigherPowers

/-! # Numerical estimates used in the period selection -/

noncomputable section
namespace BoundaryDomains.Phase

open Finset Filter Topology
open scoped Classical ComplexOrder

open Real RootTable

variable {p m n k L : ℕ} {t : ℝ}

theorem theta_half : ∀ᶠ n : ℕ in atTop, (n:ℝ)/2 ≤ Chebyshev.theta n := by
  filter_upwards [small_log,eventually_ge_atTop 100] with n hs hn
  have hl : (100:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have h₁ : log ((n:ℝ)+1) ≤ 1 + log n := by
    have hc := log_le_log (by positivity : (0:ℝ) < n+1)
      (show (n:ℝ)+1 ≤ 2*n by linarith)
    rw [log_mul (by norm_num) hp.ne'] at hc
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hlog : 4/7 ≤ log 2 := by
    have hs2 : (7:ℝ)/5 ≤ √2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤2),sqrt_nonneg 2]
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<7/5)
    have hr := log_le_log (by norm_num) hs2
    rw [log_sqrt (by norm_num)] at hr
    norm_num at h
    linarith
  have h₂ := mul_le_mul_of_nonneg_left hlog hp.le
  have h₃ := mul_le_mul_of_nonneg_left hs (sqrt_nonneg (n:ℝ))
  have h₄ : √(n:ℝ) ≤ n := by nlinarith [sq_sqrt hp.le]
  refine le_trans ?_ (sharp_theta n)
  nlinarith [sq_sqrt hp.le]

theorem theta_double (n : ℕ) : Chebyshev.theta n ≤ 2 * n * log 2 := by
  refine (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)).trans_eq ?_
  rw [show (4:ℝ) = 2^2 by norm_num,log_pow,Nat.cast_ofNat]
  ring

theorem count_four : ∀ᶠ n : ℕ in atTop, (n.primeCounting:ℝ) ≤ 4*n/log n := by
  filter_upwards [counting_bound,eventually_ge_atTop 1] with n hn hp
  have h : log 4 + 1 ≤ 4 := by linarith [log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)]
  exact hn.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n)) (log_natCast_nonneg _))

end BoundaryDomains.Phase
