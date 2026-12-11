import Theoretical.Probability.GaussianTableApproxSampler

/-! # Event-probability form of the exact Gaussian sampler comparison -/
namespace NuSeal.InnerMatrixScheme
open scoped BigOperators
open FiniteRealLaw

noncomputable def integerEventProbability (f : Int → ℝ) (G : Int → Prop) : ℝ := by
  classical
  exact ∑' z : Int, if G z then f z else 0

theorem integerEventWeight_summable (f : Int → ℝ) (hf : Summable f) (G : Int → Prop) [DecidablePred G] :
    Summable (fun z => if G z then f z else 0) := by
  classical
  apply (hf.indicator {z | G z}).congr
  intro z
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]

/-- Equal total masses sharpen the event error from L1 to half-L1. -/
theorem integerEventProbability_sub_le (f g : Int → ℝ) (hf : Summable f) (hg : Summable g)
    (htotal : (∑' z, f z) = ∑' z, g z) (G : Int → Prop) :
    |integerEventProbability f G - integerEventProbability g G| ≤ integerTotalVariation f g := by
  classical
  let d : Int → ℝ := fun z => f z - g z
  have hd : Summable d := hf.sub hg
  have hzero : (∑' z, d z) = 0 := by
    rw [show d = fun z => f z - g z from rfl, hf.tsum_sub hg, htotal, sub_self]
  have hde := integerEventWeight_summable d hd G
  have heq : integerEventProbability f G - integerEventProbability g G =
      ∑' z, if G z then d z else 0 := by
    unfold integerEventProbability
    rw [← (integerEventWeight_summable f hf G).tsum_sub (integerEventWeight_summable g hg G)]
    apply tsum_congr
    intro z
    split_ifs <;> simp [d]
  rw [heq]
  have hup : (∑' z, if G z then d z else 0) ≤ (∑' z, |d z|) / 2 := by
    have hp : ∀ z, (if G z then d z else 0) ≤ (|d z| + d z) / 2 := by
      intro z
      have ha := le_abs_self (d z)
      have hb := neg_le_abs (d z)
      dsimp [d] at ha hb ⊢
      split_ifs <;> linarith only [ha, hb]
    have h := Summable.tsum_le_tsum hp hde ((hd.abs.add hd).div_const 2)
    rw [tsum_div_const, hd.abs.tsum_add hd, hzero, add_zero] at h
    exact h
  have hlo : -(∑' z, if G z then d z else 0) ≤ (∑' z, |d z|) / 2 := by
    have hp : ∀ z, -(if G z then d z else 0) ≤ (|d z| - d z) / 2 := by
      intro z
      have ha := le_abs_self (d z)
      have hb := neg_le_abs (d z)
      dsimp [d] at ha hb ⊢
      split_ifs <;> linarith only [ha, hb]
    have h := Summable.tsum_le_tsum hp hde.neg ((hd.abs.sub hd).div_const 2)
    rw [tsum_neg, tsum_div_const, hd.abs.tsum_sub hd, hzero, sub_zero] at h
    exact h
  change |∑' z, if G z then d z else 0| ≤ (∑' z, |d z|) / 2
  exact abs_le.mpr ⟨by linarith only [hlo], hup⟩

theorem tableExtend_eventProbability (c : Config) (μ : FiniteRealLaw (Fin c.tableEntries))
    (G : Int → Prop) : integerEventProbability (tableExtend c μ.weight) G =
      μ.prob (fun j => G (tableInteger c j)) := by
  classical
  have hp : ∀ z : Int, (if G z then tableExtend c μ.weight z else 0) =
      tableExtend c (fun j => if G (tableInteger c j) then μ.weight j else 0) z := by
    intro z
    by_cases hz : ∃ j, tableInteger c j = z
    · obtain ⟨j, rfl⟩ := hz
      simp
    · rw [tableExtend_outside _ _ _ hz, tableExtend_outside _ _ _ hz]
      simp
  unfold integerEventProbability
  simp_rw [hp]
  rw [tableExtend_tsum]
  simp [prob, expect, indicator, mul_ite]

theorem actualNoise_eventProbability (c : Config) (G : Int → Prop) :
    integerEventProbability (actualNoiseWeight c) G =
      (uniform (NoiseTape c)).prob (fun tape => G (sampleNoise c tape)) := by
  rw [actualNoiseWeight, tableExtend_eventProbability, noiseIndexLaw, prob_map]
  rfl

/-- Every event of the actual sampler differs from the true infinite Gaussian
by at most the original single-coordinate statistical-error budget. -/
theorem actualNoise_gaussian_event_error (c : Config) (hn : 16 ≤ c.n) (G : Int → Prop) :
    |(uniform (NoiseTape c)).prob (fun tape => G (sampleNoise c tape)) -
      integerEventProbability (idealGaussianWeight c.n) G| ≤ ((2 : ℝ) ^ (4 * c.n))⁻¹ := by
  rw [← actualNoise_eventProbability]
  exact (integerEventProbability_sub_le _ _ (actualNoiseWeight_summable c)
    (idealGaussianWeight_summable c.n (by omega))
    (by rw [actualNoiseWeight_total, idealGaussianWeight_total c (by omega)]) G).trans
      (actualNoiseWeight_gaussian_totalVariation_le c hn)

end NuSeal.InnerMatrixScheme
