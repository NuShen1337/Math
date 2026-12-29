import Theoretical.Inverse.RateLaw.TerminalBarriers

/-! # Turning the necessary errors into a lower bound on the number of levels -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {A B : Square d} {V J W : Type}

theorem gauge_limit (u : Bool) (hp : 0 < p) (ht : 0 < t) (hc : 1 ≤ c)
    (he : (if u then (1/2:ℝ)^(3*(radix p)^n) else 1/(radix p:ℝ)^n) ≤ c*t) :
    gauge u t ≤ (c+3)*(radix p:ℝ)^n := by
  have ha : (1:ℝ) < radix p := by exact_mod_cast radix_large hp
  have hb : (0:ℝ) < radix p := by linarith
  have h₀ : 1 ≤ (radix p:ℝ)^n := one_le_pow₀ ha.le
  have h₁ : 0 < c := by linarith
  cases u
  · change 1/(radix p:ℝ)^n ≤ c*t at he
    change 1/t ≤ _
    rw [div_le_iff₀ ht]
    rw [div_le_iff₀ (by positivity)] at he
    nlinarith [mul_pos ht (pow_pos hb n)]
  · change (1/2:ℝ)^(3*(radix p)^n) ≤ c*t at he
    rw [div_pow,one_pow,div_le_iff₀ (by positivity)] at he
    have h₂ : 1/t ≤ c * 2^(3*(radix p)^n) := by
      rw [div_le_iff₀ ht]
      linarith
    have hs := Real.log_le_log (by positivity) h₂
    rw [Real.log_mul h₁.ne' (by positivity),Real.log_pow,Nat.cast_mul,Nat.cast_ofNat,
      Nat.cast_pow] at hs
    refine hs.trans ?_
    have h₃ := Real.log_le_sub_one_of_pos h₁
    have h₄ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    nlinarith [mul_le_mul_of_nonneg_left h₄ (pow_nonneg hb.le n),mul_le_mul_of_nonneg_left h₀ h₁.le]

end BoundaryDomains.Rates
