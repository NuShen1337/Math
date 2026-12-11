import Theoretical.Probability.GaussianTableApprox
import Theoretical.Probability.FiniteVariation

/-! # Normalization of the actual rational Gaussian table

The quantitative estimate uses the exact rounded integer table and the
original choices of table precision and Taylor length.
-/
open scoped BigOperators
namespace NuSeal.FiniteRealLaw
variable {A : Type*} [Fintype A]

noncomputable def normalizeWeights (w : A → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hW : 0 < ∑ a, w a) : FiniteRealLaw A where
  weight a := w a / ∑ b, w b
  nonneg a := div_nonneg (hw a) hW.le
  total := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ (ne_of_gt hW)

/-- Normalizing nonnegative weights costs at most their L1 discrepancy divided
by the comparison normalizing constant. -/
theorem totalVariation_normalizeWeights_le (w v : A → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hv : ∀ a, 0 ≤ v a)
    (hW : 0 < ∑ a, w a) (hV : 0 < ∑ a, v a) :
    totalVariation (normalizeWeights w hw hW) (normalizeWeights v hv hV) ≤
      (∑ a, |w a - v a|) / (∑ a, v a) := by
  let W := ∑ a, w a
  let V := ∑ a, v a
  have hWp : 0 < W := hW
  have hVp : 0 < V := hV
  have hfirst : (∑ a, |w a / W - w a / V|) = |V - W| / V := by
    simp_rw [div_eq_mul_inv, ← mul_sub, abs_mul, abs_of_nonneg (hw _)]
    rw [← Finset.sum_mul]
    change W * |W⁻¹ - V⁻¹| = |V - W| / V
    have habs : W * |W⁻¹ - V⁻¹| = |W * (W⁻¹ - V⁻¹)| := by
      rw [abs_mul, abs_of_pos hWp]
    rw [habs]
    have he : W * (W⁻¹ - V⁻¹) = (V - W) / V := by
      field_simp [ne_of_gt hWp, ne_of_gt hVp]
    rw [he, abs_div, abs_of_pos hVp]
  have hsecond : (∑ a, |w a / V - v a / V|) = (∑ a, |w a - v a|) / V := by
    simp_rw [← sub_div, abs_div, abs_of_pos hVp]
    simp only [div_eq_mul_inv, Finset.sum_mul]
  have herr : |V - W| ≤ ∑ a, |w a - v a| := by
    dsimp [W, V]
    rw [← Finset.sum_sub_distrib]
    simpa only [abs_sub_comm] using Finset.abs_sum_le_sum_abs (fun a => v a - w a) Finset.univ
  have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ =>
    abs_sub_le (w a / W) (w a / V) (v a / V))
  rw [Finset.sum_add_distrib, hfirst, hsecond] at h
  have hd := div_le_div_of_nonneg_right herr hV.le
  change (∑ a, |w a / W - v a / V|) / 2 ≤ _
  change (∑ a, |w a / W - v a / V|) / 2 ≤ (∑ a, |w a - v a|) / V
  linarith

theorem normalizeWeights_scale (w : A → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hW : 0 < ∑ a, w a) (s : ℝ) (hs : 0 < s) :
    normalizeWeights (fun a => s * w a) (fun a => mul_nonneg hs.le (hw a))
      (by rw [← Finset.mul_sum]; exact mul_pos hs hW) = normalizeWeights w hw hW := by
  apply eq_of_weight_eq
  funext a
  simp only [normalizeWeights, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (ne_of_gt hs)

end NuSeal.FiniteRealLaw
namespace NuSeal.InnerMatrixScheme
open FiniteRealLaw

theorem idealTableWeight_nonneg (c : Config) (j : Fin c.tableEntries) :
    0 ≤ idealTableWeight c j := (Real.exp_pos _).le

theorem idealTableWeight_center (c : Config) : idealTableWeight c (tableCenter c) = 1 := by
  simp [idealTableWeight, gaussianExponent, tableInteger, tableCenter]

theorem idealTableWeight_sum_one_le (c : Config) : 1 ≤ ∑ j, idealTableWeight c j := by
  have h := Finset.single_le_sum (f := idealTableWeight c)
    (fun j _ => idealTableWeight_nonneg c j) (Finset.mem_univ (tableCenter c))
  simpa only [idealTableWeight_center] using h

theorem idealTableWeight_sum_pos (c : Config) : 0 < ∑ j, idealTableWeight c j :=
  lt_of_lt_of_le zero_lt_one (idealTableWeight_sum_one_le c)

theorem tableWeight_sum_pos (c : Config) : 0 < ∑ j, (tableWeight c j : ℝ) := by
  have h := tableTotal_pos c
  simp only [tableTotal, tableList, List.sum_ofFn] at h
  exact_mod_cast h

noncomputable def tableNormalizedLaw (c : Config) : FiniteRealLaw (Fin c.tableEntries) :=
  normalizeWeights (fun j => (tableWeight c j : ℝ)) (fun _ => Nat.cast_nonneg _) (tableWeight_sum_pos c)

noncomputable def idealTableLaw (c : Config) : FiniteRealLaw (Fin c.tableEntries) :=
  normalizeWeights (idealTableWeight c) (idealTableWeight_nonneg c) (idealTableWeight_sum_pos c)

theorem tableNormalizedLaw_weight (c : Config) (j : Fin c.tableEntries) :
    (tableNormalizedLaw c).weight j = (tableWeight c j : ℝ) / tableTotal c := by
  simp only [tableNormalizedLaw, normalizeWeights, tableTotal, tableList, List.sum_ofFn,
    Nat.cast_sum]

/-- The precision chosen in the original program absorbs the number of table
entries and leaves three extra bits beyond its `8n` decay. -/
theorem tableEntries_div_precision_le (c : Config) :
    (c.tableEntries : ℝ) / (2 : ℝ) ^ c.tablePrecision ≤
      1 / (8 * (2 : ℝ) ^ (8 * c.n)) := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) (8 * c.tableEntries)
  have h' : (8 : ℝ) * c.tableEntries ≤ (2 : ℝ) ^ Nat.clog 2 (8 * c.tableEntries) := by
    exact_mod_cast h
  unfold Config.tablePrecision
  rw [pow_add]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_left h' (show (0 : ℝ) ≤ 2 ^ (8 * c.n) by positivity)]

/-- Total variation between the normalized actual table and the ideal
Gaussian conditioned on the finite table. This holds even at `n = 0`. -/
theorem tableNormalizedLaw_totalVariation_le (c : Config) :
    totalVariation (tableNormalizedLaw c) (idealTableLaw c) ≤
      1 / (8 * (2 : ℝ) ^ (8 * c.n)) := by
  let s : ℝ := 2 ^ c.tablePrecision
  have hs : 0 < s := by dsimp [s]; positivity
  have hnorm := normalizeWeights_scale (idealTableWeight c) (idealTableWeight_nonneg c)
    (idealTableWeight_sum_pos c) s hs
  have h := totalVariation_normalizeWeights_le (fun j => (tableWeight c j : ℝ))
    (fun j => s * idealTableWeight c j) (fun _ => Nat.cast_nonneg _)
    (fun j => mul_nonneg hs.le (idealTableWeight_nonneg c j)) (tableWeight_sum_pos c)
    (by rw [← Finset.mul_sum]; exact mul_pos hs (idealTableWeight_sum_pos c))
  rw [hnorm] at h
  change totalVariation (tableNormalizedLaw c) (idealTableLaw c) ≤ _ at h
  apply le_trans h
  have herr : (∑ j, |(tableWeight c j : ℝ) - s * idealTableWeight c j|) ≤ c.tableEntries := by
    calc
      _ ≤ ∑ _ : Fin c.tableEntries, (1 : ℝ) := Finset.sum_le_sum (fun j _ => tableWeight_error c j)
      _ = _ := by simp
  have hsum : s ≤ ∑ j, s * idealTableWeight c j := by
    rw [← Finset.mul_sum]
    nlinarith [idealTableWeight_sum_one_le c]
  apply le_trans (div_le_div₀ (Nat.cast_nonneg c.tableEntries) herr hs hsum)
  exact tableEntries_div_precision_le c

end NuSeal.InnerMatrixScheme
