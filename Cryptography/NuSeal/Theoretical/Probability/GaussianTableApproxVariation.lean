import Theoretical.Probability.GaussianTableApproxInfinite

/-! # Total variation from the finite table to the infinite Gaussian -/
namespace NuSeal.InnerMatrixScheme
open scoped BigOperators
open FiniteRealLaw

/-- Half-L1 distance of two real weight functions on all integers. -/
noncomputable def integerTotalVariation (f g : Int → ℝ) : ℝ :=
  (∑' z : Int, |f z - g z|) / 2

theorem integerTotalVariation_nonneg (f g : Int → ℝ) : 0 ≤ integerTotalVariation f g :=
  div_nonneg (tsum_nonneg (fun z => abs_nonneg _)) (by norm_num)

theorem integerTotalVariation_triangle (f g h : Int → ℝ)
    (hf : Summable f) (hg : Summable g) (hh : Summable h) :
    integerTotalVariation f h ≤ integerTotalVariation f g + integerTotalVariation g h := by
  have he := Summable.tsum_le_tsum (fun z => abs_sub_le (f z) (g z) (h z))
    (hf.sub hh).abs ((hf.sub hg).abs.add (hg.sub hh).abs)
  rw [Summable.tsum_add (hf.sub hg).abs (hg.sub hh).abs] at he
  unfold integerTotalVariation
  linarith

theorem integerTotalVariation_tableExtend (c : Config)
    (μ ν : FiniteRealLaw (Fin c.tableEntries)) :
    integerTotalVariation (tableExtend c μ.weight) (tableExtend c ν.weight) =
      totalVariation μ ν := by
  unfold integerTotalVariation totalVariation
  simp_rw [tableExtend_abs_sub]
  rw [tableExtend_tsum]

theorem idealTableLaw_integer_variation (c : Config) (hn : 0 < c.n) :
    integerTotalVariation (tableExtend c (idealTableLaw c).weight)
      (idealGaussianWeight c.n) = gaussianTail c.n / gaussianTotal c.n := by
  let Zt : ℝ := ∑ j, idealTableWeight c j
  let Z : ℝ := gaussianTotal c.n
  have ht : 0 < Zt := idealTableWeight_sum_pos c
  have hz : 0 < Z := lt_of_lt_of_le zero_lt_one (gaussianTotal_one_le c hn)
  have hsplit : Z = Zt + gaussianTail c.n := gaussianTotal_split c hn
  have htz : Zt ≤ Z := by linarith [gaussianTail_nonneg c.n]
  have hinv : 0 ≤ 1 / Zt - 1 / Z :=
    sub_nonneg.mpr (one_div_le_one_div_of_le ht htz)
  have hpoint : ∀ z : Int,
      |tableExtend c (idealTableLaw c).weight z - idealGaussianWeight c.n z| =
        tableExtend c (idealTableWeight c) z * (1 / Zt - 1 / Z) +
          gaussianOutsideWeight c.n z / Z := by
    intro z
    change |tableExtend c (fun j => idealTableWeight c j / Zt) z - gaussianWeight c.n z / Z| = _
    rw [tableExtend_div]
    by_cases hi : ∃ j, tableInteger c j = z
    · have hb := (tableInteger_range c z).mp hi
      obtain ⟨j, rfl⟩ := hi
      rw [tableExtend_at, gaussianOutsideWeight, ite_eq_left hb, zero_div, add_zero]
      change |idealTableWeight c j / Zt - idealTableWeight c j / Z| = _
      rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_sub, abs_mul,
        abs_of_nonneg (idealTableWeight_nonneg c j)]
      rw [abs_of_nonneg (show 0 ≤ Zt⁻¹ - Z⁻¹ by simpa only [one_div] using hinv)]
      simp only [one_div]
    · have hout := fun h => hi ((tableInteger_range c z).mpr h)
      rw [tableExtend_outside _ _ _ hi, zero_div, zero_sub, abs_neg,
        gaussianOutsideWeight, ite_eq_right hout, zero_mul, zero_add,
        abs_of_nonneg (div_nonneg (gaussianWeight_pos _ _).le hz.le)]
  unfold integerTotalVariation
  simp_rw [hpoint]
  rw [Summable.tsum_add ((tableExtend_summable c _).mul_right _)
    ((gaussianOutsideWeight_summable c.n hn).div_const _),
    tsum_mul_right, tableExtend_tsum, tsum_div_const, gaussianOutsideWeight_tsum c.n hn]
  change (Zt * (1 / Zt - 1 / Z) + gaussianTail c.n / Z) / 2 = gaussianTail c.n / Z
  have hmain : Zt * (1 / Zt - 1 / Z) = gaussianTail c.n / Z := by
    field_simp [ne_of_gt ht, ne_of_gt hz]
    rw [hsplit]
    ring
  rw [hmain]
  ring

theorem idealTableLaw_integer_variation_le (c : Config) (hn : 16 ≤ c.n) :
    integerTotalVariation (tableExtend c (idealTableLaw c).weight)
      (idealGaussianWeight c.n) ≤ 1 / (4 * (2 : ℝ) ^ (4 * c.n)) := by
  rw [idealTableLaw_integer_variation c (by omega)]
  have hz := gaussianTotal_one_le c (by omega)
  have ht := gaussianTail_nonneg c.n
  calc
    _ ≤ gaussianTail c.n := (div_le_self ht hz)
    _ ≤ _ := gaussianTail_small c.n hn

/-- Direct comparison of the normalized executable table to the full Gaussian,
including both rounding/Taylor error and the finite-support cutoff. -/
theorem tableNormalizedLaw_integer_variation_le (c : Config) (hn : 16 ≤ c.n) :
    integerTotalVariation (tableExtend c (tableNormalizedLaw c).weight)
      (idealGaussianWeight c.n) ≤
        1 / (8 * (2 : ℝ) ^ (8 * c.n)) + 1 / (4 * (2 : ℝ) ^ (4 * c.n)) := by
  apply le_trans (integerTotalVariation_triangle _ (tableExtend c (idealTableLaw c).weight) _
    (tableExtend_summable c _) (tableExtend_summable c _)
    (idealGaussianWeight_summable c.n (by omega)))
  rw [integerTotalVariation_tableExtend]
  exact add_le_add (tableNormalizedLaw_totalVariation_le c) (idealTableLaw_integer_variation_le c hn)

end NuSeal.InnerMatrixScheme
