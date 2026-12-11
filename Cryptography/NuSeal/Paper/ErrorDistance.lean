module

public import Paper.ErrorSampler
public import Paper.IdealCorrectness

@[expose] public section
namespace NuSeal.OriginalScalar
open MeasureTheory BatchCCA FiniteLaw Real

private theorem telescope (f : ℤ → ℝ) (a z : ℤ) (N : ℕ) :
    f (max a (min z (a+N))) = f (a+N) + ∑ i : Fin N,
      (if z ≤ a+i.val then (1:ℝ) else 0) * (f (a+i.val)-f (a+i.val+1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc,Fin.val_last,Nat.cast_succ]
    by_cases hz : z ≤ a+N
    · have x : min z (a+(N+1)) = min z (a+N) := by omega
      rw [x,ih,ite_eq_left hz,one_mul,← add_assoc a]; ring
    · have x : max a (min z (a+(N+1))) = a+(N+1) := by omega
      have y : max a (min z (a+N)) = a+N := by omega
      rw [y] at ih; rw [x,ite_eq_right hz,zero_mul]; linarith

private abbrev clip (z : ℤ) := max (-(errorLimit:ℤ)) (min z (errorLimit:ℤ))
private abbrev lastCell (f : ZMod q → ℝ) := f (errorLimit : ℕ)
private def jump (f : ZMod q → ℝ) (i : errorCuts) := f (cutIndex i : ZMod q) - f ((cutIndex i+1 : ℤ) : ZMod q)

private theorem clipped (f : ZMod q → ℝ) (z : ℤ) :
    f (clip z : ZMod q) = lastCell f + ∑ i : errorCuts,
        (if z ≤ cutIndex i then (1:ℝ) else 0) * jump f i := by
  have eqn : -(errorLimit:ℤ) + ((2*errorLimit : ℕ) : ℤ) = errorLimit := by norm_num [errorLimit,sigma]
  have eqi (i : errorCuts) : -(errorLimit:ℤ)+i.val = cutIndex i := by dsimp only [cutIndex]; ring
  have h := telescope (fun z : ℤ => f (z : ZMod q)) (-(errorLimit:ℤ)) z (2*errorLimit)
  simpa only [eqn,eqi,Int.cast_natCast,clip,jump,lastCell] using h

private def wordStep (i : errorCuts) (w : Word 1089) : ℝ := if errorValue w ≤ cutIndex i then 1 else 0

private theorem native_test (f : ZMod q → ℝ) : wordErrorLaw.avg f =
    lastCell f + ∑ i : errorCuts, (mean (wordStep i))*jump f i := by
  unfold wordErrorLaw; rw [avg_push]
  have point (w : Word 1089) : f (errorValue w : ZMod q) = lastCell f + ∑ i, wordStep i w * jump f i := by
    have h := locate_range (fun k => decide (((2*w.toNat+1 : ℕ):ℚ)/2^1090 ≤ errorMid k))
      (-(errorLimit:ℤ)) errorLimit (by decide)
    change -(errorLimit:ℤ) ≤ errorValue w ∧ errorValue w ≤ errorLimit at h
    simpa only [clip,min_eq_left h.2,max_eq_right h.1,wordStep] using clipped f (errorValue w)
  simp_rw [point]
  rw [avg_uniform,mean_add,mean_const]; apply congrArg (lastCell f + ·)
  unfold mean; rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl; intro i _
  rw [← Finset.sum_mul]; ring

private noncomputable def clippedTest (f : ZMod q → ℝ) (x : ℝ) := density x * f (clip ⌊x+1/2⌋ : ZMod q)

private theorem clipped_integral (f : ZMod q → ℝ) :
    Integrable (clippedTest f) ∧ (∫ x : ℝ, clippedTest f x)/normalScale =
    lastCell f + ∑ i : errorCuts, errorCDF (cutIndex i)*jump f i := by
  let base (x : ℝ) := density x * lastCell f
  let g (i : errorCuts) (x : ℝ) := (density x * step (cutIndex i) x) * jump f i
  have eqn : clippedTest f = fun x : ℝ => base x + ∑ i, g i x := by
    funext x; simp only [clippedTest,clipped,mul_add,Finset.mul_sum,g,base,step,mul_assoc]
  have ib : Integrable base := (integrable_exp_neg_mul_sq positive_rate).mul_const _
  have ig (i : errorCuts) : Integrable (g i) := (step_integrable _).mul_const _
  have isum := integrable_finsetSum Finset.univ (fun i _ => ig i)
  rw [eqn]; refine ⟨ib.add isum, ?_⟩
  rw [integral_add ib isum, integral_finsetSum _ (fun i _ => ig i),add_div,Finset.sum_div]
  simp only [base,g,integral_mul_const,errorCDF]
  have norm : (∫ x : ℝ, density x) = normalScale := integral_gaussian rate
  rw [norm]; apply congrArg₂ (·+·)
  · field_simp [scale_pos.ne']
  · apply Finset.sum_congr rfl; intro i _; ring

private theorem tail_test (f : ZMod q → ℝ) (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) :
    |(∫ x : ℝ, clippedTest f x)/normalScale - roundedLaw.avg f| ≤ 2 * exp (-(47:ℝ)^2/2) := by
  let t : ℝ := 47/sigma
  let J : ℝ := errorLimit
  let den := exp (t*J)
  let g (x : ℝ) := (density x*exp (t*x) + density x*exp (-t*x))/den
  have ij : Integrable g := ((real_moment t).1.add (real_moment (-t)).1).div_const _
  have cap (x : ℝ) : |clippedTest f x-density x*f (cell x)| ≤ g x := by
    rw [clippedTest,← mul_sub,abs_mul,abs_of_pos (exp_pos _)]
    change _ ≤ (density x*exp (t*x)+density x*exp (-t*x))/den
    rw [← mul_add,mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    have leone : |f (clip ⌊x+1/2⌋ : ZMod q)-f (cell x)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(hf (clip ⌊x+1/2⌋ : ZMod q)).1,(hf (cell x)).2],by linarith [(hf (clip ⌊x+1/2⌋ : ZMod q)).2,(hf (cell x)).1]⟩
    have tpos : 0 ≤ t := by norm_num [t,sigma]
    by_cases h : -(errorLimit:ℤ) ≤ ⌊x+1/2⌋ ∧ ⌊x+1/2⌋ ≤ errorLimit
    · rw [show clip ⌊x+1/2⌋ = ⌊x+1/2⌋ by simp only [clip,min_eq_left h.2,max_eq_right h.1]]
      simp only [cell,sub_self,abs_zero]; positivity
    · apply leone.trans; apply (one_le_div (exp_pos _)).mpr
      push Not at h
      by_cases lo : -(errorLimit:ℤ) ≤ ⌊x+1/2⌋
      · have small : (errorLimit:ℤ)+1 ≤ ⌊x+1/2⌋ := by have := h lo; omega
        have hs : J+1 ≤ (⌊x+1/2⌋:ℝ) := by simpa only [Int.cast_add,Int.cast_neg,Int.cast_one,Int.cast_natCast,J] using (Int.cast_le (R := ℝ)).mpr small
        have side : J ≤ x := by exact le_of_add_le_add_right ((hs.trans (Int.floor_le (x+1/2))).trans (add_le_add_right (by norm_num : (1/2:ℝ) ≤ 1) x))
        exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left side tpos)).trans (le_add_of_nonneg_right (exp_pos _).le)
      · have small : ⌊x+1/2⌋+1 ≤ -(errorLimit:ℤ) := by omega
        have hs : (⌊x+1/2⌋:ℝ)+1 ≤ -J := by simpa only [Int.cast_add,Int.cast_neg,Int.cast_one,Int.cast_natCast,J] using (Int.cast_le (R := ℝ)).mpr small
        have side : J ≤ -x := by simpa only [neg_neg] using neg_le_neg ((le_add_of_nonneg_right (a := x) (by norm_num : (0:ℝ) ≤ 1/2)).trans ((Int.lt_floor_add_one (x+1/2)).le.trans hs))
        have b := exp_le_exp.mpr (mul_le_mul_of_nonneg_left side tpos)
        rw [mul_neg,← neg_mul] at b
        exact b.trans (le_add_of_nonneg_left (exp_pos _).le)
  change |_/normalScale - (∑ z, gaussianMass z * f z)| ≤ _
  rw [(folded_integral f).2, ← sub_div, ← integral_sub (clipped_integral f).1 (folded_integral f).1,
    abs_div,abs_of_pos scale_pos]
  apply (div_le_div_of_nonneg_right (abs_integral_le_integral_abs.trans
    (integral_mono ((clipped_integral f).1.sub (folded_integral f).1).abs ij cap)) scale_pos.le).trans_eq
  simp only [g,integral_div, integral_add (real_moment t).1 (real_moment (-t)).1,
    (real_moment t).2,(real_moment (-t)).2,neg_sq]
  have eqn : (sigma:ℝ)^2*t^2/2 - t*J = -(47:ℝ)^2/2 := by norm_num [t,J,errorLimit,sigma]
  rw [← eqn,exp_sub]; dsimp only [den]; field_simp [scale_pos.ne']; ring

set_option exponentiation.threshold 2048 in
/-- TV of the native 1089-bit word against the untruncated rounded Gaussian modulo q. -/
theorem error_word_distance : wordErrorLaw.tv roundedLaw ≤
    (2*errorLimit:ℕ) * (cdfDiscrepancy + 1/(2:ℝ)^1089) + 2*exp (-(47:ℝ)^2/2) := by
  apply tv_le_of_tests; intro f hf
  let y := (∫ x : ℝ, clippedTest f x)/normalScale
  apply (abs_sub_le (wordErrorLaw.avg f) y (roundedLaw.avg f)).trans
  apply add_le_add _ (tail_test f hf)
  dsimp only [y]; rw [native_test,(clipped_integral f).2,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have bound (i : errorCuts) : |(mean (wordStep i)-errorCDF (cutIndex i))*jump f i| ≤
      cdfDiscrepancy + 1/(2:ℝ)^1089 := by
    have h := error_search_cdf i
    have j : |jump f i| ≤ 1 := by
      dsimp only [jump]; apply abs_le.mpr; constructor <;>
        linarith [(hf (cutIndex i : ZMod q)).1,(hf (cutIndex i : ZMod q)).2,
          (hf ((cutIndex i+1:ℤ):ZMod q)).1,(hf ((cutIndex i+1:ℤ):ZMod q)).2]
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left j (abs_nonneg _)).trans ((mul_one _).le.trans h)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)

set_option exponentiation.threshold 2048 in
/-- All 40,234 errors, with the word mesh and both Gaussian tails charged numerically. -/
theorem error_batch_distance : (m+bits:ℕ) * wordErrorLaw.tv roundedLaw <
    507608157132*cdfDiscrepancy + 1/(2:ℝ)^1050 := by
  have expo : -(47:ℝ)^2/2 < -((1104:ℕ)*log 2) := by push_cast; linarith only [log_two_lt_d9]
  have ht := exp_lt_exp.mpr expo
  rw [exp_neg,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)] at ht
  have h := mul_le_mul_of_nonneg_left error_word_distance (Nat.cast_nonneg (α := ℝ) (m+bits))
  norm_num only [m,bits,errorLimit,sigma,Nat.reduceAdd,Nat.reduceMul,Nat.cast_ofNat] at h ⊢
  linarith only [h,ht]

end NuSeal.OriginalScalar
