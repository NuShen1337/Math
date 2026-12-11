module

public import Paper.ErrorSampler
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace NuSeal.OriginalScalar.CDF
open MeasureTheory Set Real

noncomputable def primitive (z : ℝ) := ∫ x in (0:ℝ)..z, exp (-x^2/2)

theorem errorCDF_eq (k : ℤ) : errorCDF k = 1/2 + (√(2*π))⁻¹ * primitive (((k:ℝ)+1/2)/sigma) := by
  let b := (k:ℝ)+1/2
  have cut : (fun x : ℝ => density x * step k x) = (Iio b).indicator density := by
    funext x; have h : ⌊x+1/2⌋ ≤ k ↔ x < b := by
      rw [← Int.lt_add_one_iff,Int.floor_lt]; dsimp only [b]; push_cast; constructor <;> intro h <;> linarith only [h]
    simp only [step,h,Set.indicator,Set.mem_Iio,mul_ite,mul_one,mul_zero]
  have i := (integrable_exp_neg_mul_sq positive_rate)
  have half := intervalIntegral.integral_Iic_add_Ioi (f := density) (b := 0) i.integrableOn i.integrableOn
  rw [show (∫ x in Ioi 0, density x) = normalScale/2 from integral_gaussian_Ioi rate,
      show (∫ x, density x) = normalScale from integral_gaussian rate] at half
  have parts := intervalIntegral.integral_Iic_sub_Iic (f := density) (a := 0) (b := b) i.integrableOn i.integrableOn
  have scaled := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := b/sigma) density (sigma:ℝ)
  have kernel (x : ℝ) : density (sigma*x) = exp (-x^2/2) := by dsimp [rate,density,sigma]; congr 1; ring
  simp only [smul_eq_mul,kernel,mul_zero,mul_div_cancel₀ _ (by norm_num [sigma] : (sigma:ℝ) ≠ 0)] at scaled
  have scale : normalScale = (sigma:ℝ)*√(2*π) := by
    unfold normalScale; rw [show π/rate = (sigma:ℝ)^2*(2*π) by dsimp [rate,sigma]; ring, sqrt_mul (sq_nonneg _), sqrt_sq (Nat.cast_nonneg _)]
  unfold errorCDF; rw [cut,integral_indicator measurableSet_Iio,← integral_Iic_eq_integral_Iio]
  rw [show (∫ x in Iic b, density x) = normalScale/2 + (∫ x in (0:ℝ)..b,density x) by linarith only [half,parts]]
  change _ = 1/2+(√(2*π))⁻¹*primitive (b/sigma)
  rw [show (∫ x in (0:ℝ)..b,density x) = (sigma:ℝ)*primitive (b/sigma) from scaled.symm,scale]
  field_simp [show (sigma:ℝ) ≠ 0 by norm_num [sigma],ne_of_gt (sqrt_pos.mpr (by positivity : 0 < 2*π))]

theorem primitive_neg (x : ℝ) : primitive (-x) = -primitive x := by
  unfold primitive
  have h := intervalIntegral.integral_comp_neg (fun y : ℝ => exp (-y^2/2)) (a := 0) (b := x)
  simp only [neg_sq,neg_zero] at h
  rw [h,intervalIntegral.integral_symm (-x) 0]

end NuSeal.OriginalScalar.CDF
