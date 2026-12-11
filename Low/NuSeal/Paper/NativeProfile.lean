module

public import Paper.CDFPrecision
public import Paper.ErrorDistance
public import Statement.NumericalGoals

@[expose] public section
namespace NuSeal.OriginalScalar
open Real FiniteLaw BatchCCA

set_option exponentiation.threshold 2048 in
theorem cdf_discrepancy_bound : cdfDiscrepancy ≤ 32/(2:ℝ)^1089 := by
  unfold cdfDiscrepancy; apply Finset.sup'_le; intro i _
  let k := cutIndex i
  let z : ℚ := ((2*k+1:ℤ):ℚ)/(2*sigma:ℕ)
  have lim : -(errorLimit:ℤ) ≤ k ∧ k < errorLimit := by
    dsimp only [k,cutIndex]; have := i.isLt; norm_num [errorLimit,sigma] at *; omega
  have lower : (-47:ℚ) ≤ z := by
    dsimp [z,sigma]; rw [le_div_iff₀ (by norm_num)]; norm_num [errorLimit,sigma] at lim ⊢; exact_mod_cast (by omega : -12616398 ≤ 2*k+1)
  have upper : z ≤ 47 := by
    dsimp [z,sigma]; rw [div_le_iff₀ (by norm_num)]; norm_num [errorLimit,sigma] at lim ⊢; exact_mod_cast (by omega : 2*k+1 ≤ 12616398)
  have eqn : (z:ℝ) = ((k:ℝ)+1/2)/sigma := by dsimp [z,sigma]; push_cast; ring
  let y := errorCDF k
  have yr : 0 ≤ y ∧ y ≤ 1 := errorCDF_range k
  have trueCDF : y = 1/2 + (√(2*π))⁻¹ * CDF.primitive (z:ℝ) := by rw [eqn]; exact CDF.errorCDF_eq k
  change |((((cdf z 1089).1+(cdf z 1089).2)/2 : ℚ):ℝ)-y| ≤ _
  have nz : z ≠ 0 := by
    dsimp [z,sigma]; apply div_ne_zero _ (by norm_num)
    exact_mod_cast (by omega : 2*k+1 ≠ 0)
  rcases lt_or_gt_of_ne nz with neg | pos
  · have ref : 1/2+(√(2*π))⁻¹*CDF.primitive ((-z:ℚ):ℝ) = 1-y := by
      rw [Rat.cast_neg,CDF.primitive_neg,trueCDF]; ring
    have h := CDF.positive_mid (-z) (neg_pos.mpr neg) (by linarith only [lower]) (by
      dsimp only; rw [ref]; constructor <;> linarith only [yr.1,yr.2])
    rw [ref] at h
    simp only [cdf,nz,ite_false,neg,ite_true,Rat.cast_div,Rat.cast_ofNat,Rat.cast_add,
      Rat.cast_sub,Rat.cast_one] at h ⊢
    rw [abs_sub_comm] at h
    convert h using 1
    · congr 1; ring
    · unfold CDF.eps; ring
  · have h := CDF.positive_mid z pos upper (trueCDF ▸ yr)
    rw [← trueCDF] at h
    simp only [cdf,nz,ite_false,not_lt_of_gt pos,Rat.cast_div,Rat.cast_ofNat] 
    convert h using 1; unfold CDF.eps; ring

set_option exponentiation.threshold 2048 in
theorem full_error_sampler_bias : (m+bits:ℕ) * wordErrorLaw.tv roundedLaw < 1/(2:ℝ)^1044 := by
  linarith only [error_batch_distance,cdf_discrepancy_bound]

set_option exponentiation.threshold 2048 in
theorem _root_.Solution.scalar_correctness_273 : Correctness273 := by
  intro pk x ok s
  change batchFailure pk x s < _
  linarith only [native_failure_bound pk x ok s, full_error_sampler_bias]

variable {R : Type} [Fintype R] [Nonempty R] {Q D : ℕ}

set_option exponentiation.threshold 2048 in
private theorem loss_key : samplingLoss ≤ keyLaw.tv uniform + 2/(2:ℝ)^1044 := by
  unfold samplingLoss; linarith only [full_error_sampler_bias]

set_option exponentiation.threshold 2048 in
theorem native_chosen_cpa (p : CPAPlayer R) : 2*|chosenWin p-1/2| ≤
    2*lweGap (chosenTest p) + 2*(keyLaw.tv uniform) + 4/(2:ℝ)^1044 := by
  linarith only [chosen_profile p,loss_key]

set_option exponentiation.threshold 2048 in
theorem _root_.Solution.native_scalar_cca2 (adv : Adversary R Q D) :
    |realWin keygen encrypt decode adv - 1/2| ≤ 2*lweGap (lweTest adv) +
      2*(keyLaw.tv uniform) + 4/(2:ℝ)^1044 + ((Q:ℝ)+D)/(2:ℝ)^256 + Q/(2:ℝ)^273 := by
  have g := Solution.adaptive_cca2 keygen encrypt decode adv (1/(2:ℝ)^273) (by positivity)
    (fun w s => (Solution.scalar_correctness_273 _ _ (keygen_legal w) s).le)
  dsimp only [bits] at g; rw [add_div]
  linarith only [g,scalar_cpa adv,loss_key]

end NuSeal.OriginalScalar
