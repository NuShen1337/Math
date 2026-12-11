import Theoretical.Probability.GaussianTableApproxVariation
import Theoretical.Probability.ModuloSamplerTable

/-! # The actual §4.3 finite sampler is close to the infinite discrete Gaussian

All three losses are proved: rational Taylor/nearest rounding, modulo-total
sampling bias, and the cutoff of the infinite Gaussian. The theorem has no
statistical approximation hypothesis and does not claim an MGF or decryption
correctness theorem.
-/
namespace NuSeal.InnerMatrixScheme
open scoped BigOperators
open FiniteRealLaw

theorem uniformTableLaw_eq_tableNormalizedLaw (c : Config) :
    ModuloSampler.uniformTableLaw c = tableNormalizedLaw c := by
  apply eq_of_weight_eq
  funext j
  rw [ModuloSampler.uniformTableLaw_weight, tableNormalizedLaw_weight]

theorem noiseIndexLaw_tableNormalizedLaw_bound (c : Config) :
    totalVariation (noiseIndexLaw c) (tableNormalizedLaw c) ≤ ((2 : ℝ) ^ (8 * c.n + 2))⁻¹ := by
  rw [← uniformTableLaw_eq_tableNormalizedLaw]
  exact ModuloSampler.noiseIndexLaw_slack_bound c

/-- The exact probability mass function of the original fixed-bit program,
viewed on all integers rather than just its finite table indices. -/
noncomputable def actualNoiseWeight (c : Config) : Int → ℝ :=
  tableExtend c (noiseIndexLaw c).weight

theorem actualNoiseWeight_nonneg (c : Config) (z : Int) : 0 ≤ actualNoiseWeight c z :=
  tableExtend_nonneg c _ (noiseIndexLaw c).nonneg z

theorem actualNoiseWeight_summable (c : Config) : Summable (actualNoiseWeight c) :=
  tableExtend_summable c _

theorem actualNoiseWeight_total (c : Config) : (∑' z : Int, actualNoiseWeight c z) = 1 := by
  rw [actualNoiseWeight, tableExtend_tsum, (noiseIndexLaw c).total]

theorem tableExtend_weight_eq_prob (c : Config) (μ : FiniteRealLaw (Fin c.tableEntries))
    (z : Int) : tableExtend c μ.weight z = μ.prob (fun j => tableInteger c j = z) := by
  classical
  by_cases hz : ∃ j, tableInteger c j = z
  · obtain ⟨j, rfl⟩ := hz
    rw [tableExtend_at]
    have hp : (fun i => tableInteger c i = tableInteger c j) = (fun i => i = j) := by
      funext i
      exact propext (tableInteger_injective c).eq_iff
    rw [hp, prob_singleton_weight]
  · rw [tableExtend_outside _ _ _ hz]
    have hp : ∀ j, ¬tableInteger c j = z := by simpa only [not_exists] using hz
    simp [prob, expect, indicator, hp]

/-- This equality ties the real mass function back to the executable noise
program on every complete uniformly random bit tape. -/
theorem actualNoiseWeight_exact (c : Config) (z : Int) : actualNoiseWeight c z =
    (uniform (NoiseTape c)).prob (fun tape => sampleNoise c tape = z) := by
  rw [actualNoiseWeight, tableExtend_weight_eq_prob, noiseIndexLaw, prob_map]
  rfl

theorem gaussian_sampler_error_budget (n : Nat) :
    ((2 : ℝ) ^ (8 * n + 2))⁻¹ +
      (1 / (8 * (2 : ℝ) ^ (8 * n)) + 1 / (4 * (2 : ℝ) ^ (4 * n))) ≤
        ((2 : ℝ) ^ (4 * n))⁻¹ := by
  have hp : (2 : ℝ) ^ (4 * n) ≤ 2 ^ (8 * n) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hi := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 2 ^ (4 * n)) hp
  have hpos : 0 ≤ ((2 : ℝ) ^ (4 * n))⁻¹ := by positivity
  rw [pow_add]
  norm_num only [pow_succ, pow_zero, mul_one]
  simp only [one_div, mul_inv_rev] at hi ⊢
  norm_num
  nlinarith

/-- Original single-coordinate statistical-error claim, proved for the exact
finite rational table and all complete fixed-bit tapes. The sufficient bound
`n ≥ 16` in particular covers the original `n ≥ 2^20` regime. -/
theorem actualNoiseWeight_gaussian_totalVariation_le (c : Config) (hn : 16 ≤ c.n) :
    integerTotalVariation (actualNoiseWeight c) (idealGaussianWeight c.n) ≤
      ((2 : ℝ) ^ (4 * c.n))⁻¹ := by
  have htri := integerTotalVariation_triangle (actualNoiseWeight c)
    (tableExtend c (tableNormalizedLaw c).weight) (idealGaussianWeight c.n)
    (actualNoiseWeight_summable c) (tableExtend_summable c _)
    (idealGaussianWeight_summable c.n (by omega))
  simp only [actualNoiseWeight, integerTotalVariation_tableExtend] at htri
  exact (htri.trans (add_le_add (noiseIndexLaw_tableNormalizedLaw_bound c)
    (tableNormalizedLaw_integer_variation_le c hn))).trans (gaussian_sampler_error_budget c.n)

/-- The original construction's dimension threshold is preserved explicitly. -/
theorem actualNoiseWeight_gaussian_totalVariation_original (c : Config) (hn : 2 ^ 20 ≤ c.n) :
    integerTotalVariation (actualNoiseWeight c) (idealGaussianWeight c.n) ≤
      ((2 : ℝ) ^ (4 * c.n))⁻¹ :=
  actualNoiseWeight_gaussian_totalVariation_le c (by omega)

end NuSeal.InnerMatrixScheme
