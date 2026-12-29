import Theoretical.Inverse.PowerLaw.LevelRates

/-! # Controlling the rounding error uniformly in the dyadic level -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem height_positive (d : ℕ) : 0 < L.heightCost d := by
  have hh : 0 ≤ log (d:ℝ) := by
    rcases eq_zero_or_pos d with he|he
    · simp [he]
    exact Real.log_nonneg (by exact_mod_cast he)
  exact Real.rpow_pos_of_pos (by linarith) _

theorem log_split {j : ℕ} (h : 2^j ≤ d) :
    1+log (d:ℝ) ≤ (1+L.m)*(1+(j:ℝ))*(((d:ℝ)/2^j)^(L.m⁻¹)) := by
  have hd : (0:ℝ) < d := by exact_mod_cast (show 0 < 2^j by positivity).trans_le h
  have hn : (1:ℝ) ≤ d/2^j := (one_le_div (by positivity)).mpr (by exact_mod_cast h)
  have hm := L.m_positive
  have h₁ := Real.log_le_rpow_div (zero_le_one.trans hn) (inv_pos.mpr hm)
  rw [Real.log_div hd.ne' (by positivity),Real.log_pow,div_inv_eq_mul] at h₁
  have h₂ := Real.one_le_rpow hn (inv_pos.mpr hm).le
  have hj : (0:ℝ) ≤ j := Nat.cast_nonneg _
  have h₃ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (by norm_num : (0:ℝ)<2)) hj
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left h₂ hj,
    mul_nonneg (mul_nonneg hm.le hj) (zero_le_one.trans h₂)]

theorem unscale {j : ℕ} (h : 2^j ≤ d) :
    L.costScale j * (2:ℝ)^j / d ≤ (1+L.m)^L.m * L.heightCost d := by
  have hd : (0:ℝ) < d := by exact_mod_cast (show 0 < 2^j by positivity).trans_le h
  have hp : (0:ℝ) < 1+log (d:ℝ) :=
    add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg (by
      exact_mod_cast (show 1 ≤ d by exact_mod_cast hd)))
  have hm := L.m_positive
  have he := Real.rpow_le_rpow hp.le (L.log_split h) hm.le
  rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow
    (by positivity) (by positivity),Real.rpow_inv_rpow (by positivity) hm.ne'] at he
  rw [costScale,heightCost,Real.rpow_neg (by positivity),Real.rpow_neg hp.le]
  field_simp at he ⊢
  linarith only [he]

end BoundaryDomains.Clock.Curve
