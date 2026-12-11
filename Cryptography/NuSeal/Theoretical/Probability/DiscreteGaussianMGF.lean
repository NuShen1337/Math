import Theoretical.Probability.GaussianTableApproxInfinite
import MathlibImports

/-! # Exact moment-generating bound for the integer discrete Gaussian

The centered theta maximum is proved from Poisson summation. No theta bound
is assumed as an interface. All sums below run over every integer.
-/
namespace NuSeal.InnerMatrixScheme
open scoped BigOperators

/-- Every real Gaussian with an arbitrary linear tilt is summable on the integers. -/
theorem summable_exp_neg_quadratic_int (a b : ℝ) (ha : 0 < a) :
    Summable (fun j : ℤ => Real.exp (-a * (j : ℝ) ^ 2 + b * j)) := by
  have hdecay := cexp_neg_quadratic_isLittleO_abs_rpow_cocompact
    (a := (-a : ℝ)) (by simpa using neg_neg_of_pos ha) (b : ℂ) (-2)
  have hs := summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2))
    (hdecay.isBigO.comp_tendsto Int.tendsto_coe_cofinite)
  convert hs.norm using 1
  ext j
  simp [Complex.norm_exp, pow_two, Complex.mul_re]

/-- A Gaussian theta series has maximal mass when centered on the integer lattice.
The proof applies the triangle inequality to the Poisson-dual Fourier series. -/
theorem gaussian_theta_shift_le (a u : ℝ) (ha : 0 < a) :
    (∑' j : ℤ, Real.exp (-Real.pi / a * ((j : ℝ) - u) ^ 2)) ≤
      ∑' j : ℤ, Real.exp (-Real.pi / a * (j : ℝ) ^ 2) := by
  have hnorm (j : ℤ) :
      ‖Complex.exp (-Real.pi * (a : ℂ) * (j : ℂ) ^ 2 +
        2 * Real.pi * (Complex.I * u) * j)‖ =
        Real.exp (-Real.pi * a * (j : ℝ) ^ 2) := by
    rw [Complex.norm_exp]
    congr 1
    simp [pow_two, Complex.mul_re, Complex.mul_im]
  have hs : Summable (fun j : ℤ =>
      ‖Complex.exp (-Real.pi * (a : ℂ) * (j : ℂ) ^ 2 +
        2 * Real.pi * (Complex.I * u) * j)‖) := by
    simp_rw [hnorm]
    simpa only [zero_mul, add_zero, neg_mul] using
      summable_exp_neg_quadratic_int (Real.pi * a) 0 (mul_pos Real.pi_pos ha)
  have hp := Complex.tsum_exp_neg_quadratic
    (by simpa using ha : 0 < (a : ℂ).re) (Complex.I * u)
  have hz := Complex.tsum_exp_neg_mul_int_sq
    (by simpa using ha : 0 < (a : ℂ).re)
  have hshift : (∑' j : ℤ, Complex.exp (-↑Real.pi / (a : ℂ) *
      ((j : ℂ) + Complex.I * (Complex.I * u)) ^ 2)) =
      ((∑' j : ℤ, Real.exp (-Real.pi / a * ((j : ℝ) - u) ^ 2)) : ℝ) := by
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro j
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    simp [← mul_assoc, Complex.I_mul_I, sub_eq_add_neg]
  have hzero : (∑' j : ℤ, Complex.exp (-↑Real.pi / (a : ℂ) * (j : ℂ) ^ 2)) =
      ((∑' j : ℤ, Real.exp (-Real.pi / a * (j : ℝ) ^ 2)) : ℝ) := by
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro j
    rw [Complex.ofReal_exp]
    push_cast
    rfl
  have hcenter : (∑' j : ℤ, Complex.exp (-↑Real.pi * (a : ℂ) * (j : ℂ) ^ 2)) =
      ((∑' j : ℤ, Real.exp (-Real.pi * a * (j : ℝ) ^ 2)) : ℝ) := by
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro j
    rw [Complex.ofReal_exp]
    push_cast
    rfl
  rw [hshift] at hp
  rw [hzero, hcenter] at hz
  have hbound := norm_tsum_le_tsum_norm hs
  simp_rw [hnorm] at hbound
  rw [hp, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (tsum_nonneg (fun j => (Real.exp_pos _).le))] at hbound
  have hcenternorm := congrArg norm hz
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (tsum_nonneg (fun j => (Real.exp_pos _).le)),
    Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (tsum_nonneg (fun j => (Real.exp_pos _).le))] at hcenternorm
  rw [hcenternorm] at hbound
  exact (mul_le_mul_iff_right₀ (norm_pos_iff.mpr (one_div_ne_zero
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast ha.ne')))))).mp hbound

/-- Centered theta maximum, in the usual positive quadratic-coefficient form. -/
theorem gaussian_theta_shift_le' (a u : ℝ) (ha : 0 < a) :
    (∑' j : ℤ, Real.exp (-a * ((j : ℝ) - u) ^ 2)) ≤
      ∑' j : ℤ, Real.exp (-a * (j : ℝ) ^ 2) := by
  have hp : -Real.pi / (Real.pi / a) = -a := by
    field_simp [Real.pi_ne_zero]
  simpa only [hp] using gaussian_theta_shift_le (Real.pi / a) u (div_pos Real.pi_pos ha)

/-- Completing the square and the centered theta maximum give the exact
sub-Gaussian bound for every positive quadratic coefficient. -/
theorem tsum_exp_neg_quadratic_int_le (a b : ℝ) (ha : 0 < a) :
    (∑' j : ℤ, Real.exp (-a * (j : ℝ) ^ 2 + b * j)) ≤
      Real.exp (b ^ 2 / (4 * a)) * ∑' j : ℤ, Real.exp (-a * (j : ℝ) ^ 2) := by
  have he (j : ℤ) : -a * (j : ℝ) ^ 2 + b * j =
      b ^ 2 / (4 * a) + -a * ((j : ℝ) - b / (2 * a)) ^ 2 := by
    field_simp
    ring
  simp_rw [he, Real.exp_add]
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (gaussian_theta_shift_le' a (b / (2 * a)) ha)
    (Real.exp_pos _).le

/-- The exponential tilt of the exact infinite discrete Gaussian is summable. -/
theorem idealGaussianWeight_mgf_summable (n : Nat) (hn : 0 < n) (t : ℝ) :
    Summable (fun j : ℤ => idealGaussianWeight n j * Real.exp (t * j)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs := (summable_exp_neg_quadratic_int (1 / (2 * (n : ℝ) ^ 2)) t (by positivity)).div_const
    (gaussianTotal n)
  convert hs using 1
  ext j
  simp only [idealGaussianWeight, gaussianWeight, gaussianExponent, Real.exp_add]
  rw [div_mul_eq_mul_div]
  congr 2
  congr 1
  ring

/-- The exact integer Gaussian of width `n` is sub-Gaussian with parameter `n²`.
There is no finite-support conditioning or truncation in this statement. -/
theorem idealGaussianWeight_mgf_le (n : Nat) (hn : 0 < n) (t : ℝ) :
    (∑' j : ℤ, idealGaussianWeight n j * Real.exp (t * j)) ≤
      Real.exp ((n : ℝ) ^ 2 * t ^ 2 / 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have he (j : ℤ) : gaussianWeight n j * Real.exp (t * j) =
      Real.exp (-(1 / (2 * (n : ℝ) ^ 2)) * (j : ℝ) ^ 2 + t * j) := by
    rw [gaussianWeight, gaussianExponent, ← Real.exp_add]
    congr 1
    ring
  have hc (j : ℤ) : Real.exp (-(1 / (2 * (n : ℝ) ^ 2)) * (j : ℝ) ^ 2) =
      gaussianWeight n j := by
    rw [gaussianWeight, gaussianExponent]
    congr 1
    ring
  have ht : t ^ 2 / (4 * (1 / (2 * (n : ℝ) ^ 2))) = (n : ℝ) ^ 2 * t ^ 2 / 2 := by
    field_simp
    ring
  simp_rw [idealGaussianWeight, div_mul_eq_mul_div]
  rw [tsum_div_const]
  apply (div_le_iff₀ (gaussianTotal_pos n hn)).mpr
  simp_rw [he]
  have h := tsum_exp_neg_quadratic_int_le (1 / (2 * (n : ℝ) ^ 2)) t (by positivity)
  simpa only [hc, ht, gaussianTotal] using h

end NuSeal.InnerMatrixScheme

