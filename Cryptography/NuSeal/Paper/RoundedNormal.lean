module

public import Paper.ScalarHybrid
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section
namespace NuSeal.OriginalScalar
open MeasureTheory Real

noncomputable abbrev density (x : ℝ) := exp (-rate*x^2)
noncomputable abbrev cell (x : ℝ) : ZMod q := (⌊x+1/2⌋ : ℤ)
noncomputable abbrev normalScale := sqrt (Real.pi/rate)
theorem positive_rate : 0 < rate := by unfold rate; positivity
theorem scale_pos : 0 < normalScale := sqrt_pos.2 (div_pos pi_pos positive_rate)

theorem folded_integral (f : ZMod q → ℝ) :
    Integrable (fun x : ℝ => density x * f (cell x)) ∧
    (∑ z, gaussianMass z * f z) = (∫ x : ℝ, density x * f (cell x))/normalScale := by
  let piece (z : ZMod q) (x : ℝ) := if cell x = z then density x else 0
  have integr (z) : Integrable (piece z) := by
    have meas : MeasurableSet {x : ℝ | cell x = z} :=
      (MeasurableSet.of_discrete (s := {i : ℤ | (i : ZMod q) = z})).preimage
        (Int.measurable_floor.comp (measurable_id.add_const (1/2:ℝ)))
    convert (integrable_exp_neg_mul_sq positive_rate).indicator meas using 1
    funext x; simp [piece, Set.indicator, cell, density]
  have expand : (fun x : ℝ => density x * f (cell x)) =
      fun x => ∑ z, piece z x * f z := by
    funext x; simp only [piece, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [expand]
  refine ⟨integrable_finsetSum _ (fun z _ => (integr z).mul_const _), ?_⟩
  rw [integral_finsetSum _ (fun z _ => (integr z).mul_const _), Finset.sum_div]
  apply Finset.sum_congr rfl; intro z _
  rw [integral_mul_const]; change (_ / _)*_ = _; ring

theorem real_moment (t : ℝ) :
    Integrable (fun x : ℝ => density x * exp (t*x)) ∧
    (∫ x : ℝ, density x * exp (t*x)) = normalScale * exp ((sigma:ℝ)^2*t^2/2) := by
  let v := t/(2*rate)
  have sq (x : ℝ) : density x * exp (t*x) =
      density (x + -v) * exp ((sigma:ℝ)^2*t^2/2) := by
    rw [← exp_add, ← exp_add]; congr 1; dsimp [v,rate,sigma]; ring
  simp_rw [sq]
  exact ⟨((integrable_exp_neg_mul_sq positive_rate).comp_add_right (-v)).mul_const _,
    by rw [integral_mul_const, integral_add_right_eq_self density, integral_gaussian]⟩

private theorem opposite : ∀ᵐ x : ℝ, cell (-x) = -cell x := by
  filter_upwards [(Set.countable_range (fun k : ℤ => (k:ℝ)-1/2)).ae_notMem volume] with x hx
  have lo := Int.floor_le (x+1/2)
  have hi := Int.lt_floor_add_one (x+1/2)
  have strict : (⌊x+1/2⌋ : ℝ) < x+1/2 := lo.lt_of_ne (fun h => hx ⟨⌊x+1/2⌋, by linarith⟩)
  have hf : ⌊-x+1/2⌋ = -⌊x+1/2⌋ := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  simp only [cell,hf,Int.cast_neg]

private theorem fold_odd (z : ZMod q) : (-z).valMinAbs = -z.valMinAbs :=
  ZMod.valMinAbs_neg_of_ne_half (by change 2*z.val ≠ 68719476767; omega)

/-- A signed lift modulo the odd modulus. Rounding costs at most half a unit in the exponent. -/
theorem rounded_mgf (t : ℝ) :
    (∑ z : ZMod q, gaussianMass z * exp (t*z.valMinAbs)) ≤
      exp (|t|/2 + (sigma:ℝ)^2*t^2/2) := by
  let h (z : ZMod q) := exp (t*z.valMinAbs)
  let k (z : ZMod q) := cosh (t*z.valMinAbs)
  have sym : (∫ x : ℝ, density x * h (cell x)) =
      ∫ x : ℝ, density x * h (-cell x) := by
    rw [← integral_neg_eq_self (fun x : ℝ => density x * h (cell x)) volume]
    apply integral_congr_ae; filter_upwards [opposite] with x hx
    simp only [density, neg_sq, hx]
  have even : (∫ x : ℝ, density x * h (cell x)) =
      ∫ x : ℝ, density x * k (cell x) := by
    have point (x : ℝ) : density x * k (cell x) =
        (density x * h (cell x) + density x * h (-cell x))/2 := by
      simp only [h,k,cosh_eq,fold_odd,Int.cast_neg,mul_neg]; ring
    simp_rw [point]; rw [integral_div, integral_add (folded_integral h).1
      (folded_integral (fun z => h (-z))).1, ← sym]; ring
  have major (x : ℝ) : density x * k (cell x) ≤
      (density x * exp (t*x) + density x * exp (-t*x))/2 * exp (|t|/2) := by
    have c : cosh (t*(cell x).valMinAbs) ≤ cosh (t*(⌊x+1/2⌋:ℝ)) := by
      apply cosh_le_cosh.mpr
      rw [abs_mul, abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact_mod_cast (show |(cell x).valMinAbs| ≤ |⌊x+1/2⌋| by
        simpa only [Int.abs_eq_natAbs] using Int.ofNat_le.mpr (ZMod.natAbs_min_of_le_div_two q
          (cell x).valMinAbs ⌊x+1/2⌋ (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)))
    have round : |(⌊x+1/2⌋:ℝ)-x| ≤ 1/2 := abs_le.mpr
      ⟨by linarith [Int.lt_floor_add_one (x+1/2)], by linarith [Int.floor_le (x+1/2)]⟩
    have diff : |t*((⌊x+1/2⌋:ℝ)-x)| ≤ |t|/2 := by
      rw [abs_mul]; linarith [mul_le_mul_of_nonneg_left round (abs_nonneg t)]
    have ⟨a,b⟩ := abs_le.mp diff
    have pos := exp_le_exp.mpr (by linarith only [b, mul_sub t (⌊x+1/2⌋:ℝ) x] :
      t*(⌊x+1/2⌋:ℝ) ≤ t*x+|t|/2)
    have neg := exp_le_exp.mpr (by nlinarith only [a] :
      -(t*(⌊x+1/2⌋:ℝ)) ≤ -t*x+|t|/2)
    rw [exp_add] at pos neg
    rw [cosh_eq (t*(⌊x+1/2⌋:ℝ))] at c
    change density x * cosh _ ≤ _
    have z := mul_le_mul_of_nonneg_left (show cosh (t*(cell x).valMinAbs) ≤
      (exp (t*x)*exp (|t|/2) + exp (-t*x)*exp (|t|/2))/2 by linarith) (exp_pos (-rate*x^2)).le
    convert z using 1; ring
  have im := integral_mono (folded_integral k).1
    ((((real_moment t).1.add (real_moment (-t)).1).div_const 2).mul_const _) major
  rw [integral_mul_const, integral_div] at im
  simp only [Pi.add_apply] at im
  rw [integral_add (real_moment t).1 (real_moment (-t)).1,
    (real_moment t).2, (real_moment (-t)).2, neg_sq] at im
  change (∑ z, gaussianMass z * h z) ≤ _
  rw [(folded_integral h).2, even]
  apply (div_le_iff₀ scale_pos).mpr
  rw [exp_add]; convert im using 1; ring

end NuSeal.OriginalScalar
