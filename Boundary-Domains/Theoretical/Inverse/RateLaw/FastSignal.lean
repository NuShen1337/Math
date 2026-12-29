import Theoretical.Inverse.RateLaw.FirstSignal

/-! # Decay under the polynomial map and a sufficient depth for either list -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {A B : Square d} {V J W : Type}

theorem fast_signal (hm : 0 < m) (p n : ℕ) :
    signal m (degree true p) (ratio true p) (n+1) ≤ (1/2:ℝ)^((radix p)^n) := by
  induction n with
  | zero => simp [signal_next hm,signal_zero,ratio]
  | succ n ih =>
    have h₀ := (signal_range (by norm_num [ratio] : 0 ≤ ratio true p) (by norm_num [ratio])
      m (degree true p) (n+1)).1
    rw [signal_next hm,pow_succ (radix p),pow_mul]
    refine (mul_le_of_le_one_left (pow_nonneg h₀ _) ?_).trans (pow_le_pow_left₀ h₀ ih _)
    norm_num [ratio]

theorem signal_enough (u : Bool) (hm : 0 < m) (hp : 0 < p) (ht : 0 < t)
    (hn : 2*gauge u t ≤ (radix p:ℝ)^n) :
    signal m (degree u p) (ratio u p) (n+1) ≤ t := by
  have ha : (1:ℝ) < radix p := by exact_mod_cast radix_large hp
  have hb : (0:ℝ) < radix p := by linarith
  cases u
  · rw [first_signal hm,one_div_le (by positivity) ht]
    change 2*(1/t) ≤ _ at hn
    have h₁ : 0 < 1/t := by positivity
    exact (show 1/t ≤ (radix p:ℝ)^n by linarith).trans
      (pow_le_pow_right₀ ha.le (Nat.le_succ n))
  · refine (fast_signal hm p n).trans ?_
    rw [div_pow,one_pow,one_div_le (by positivity) ht,← Real.log_le_log_iff (by positivity)
      (by positivity),Real.log_pow,Nat.cast_pow]
    change 2*Real.log (1/t) ≤ _ at hn
    have he : 1/2 ≤ Real.log 2 := by
      convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2) using 1
      norm_num
    linarith [mul_le_mul_of_nonneg_left he (pow_nonneg hb.le n)]

end BoundaryDomains.Rates
