import MathlibImports

namespace NuSeal

theorem bernoulli_den_pos (mu x : ℝ) (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1) :
    0 < 1 - mu + mu * Real.exp x := by
  rcases eq_or_lt_of_le hmu0 with h | h
  · rw [← h]
    norm_num
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hmu1)
      (mul_pos h (Real.exp_pos x))

private noncomputable def bernoulliLogGap (mu x : ℝ) : ℝ :=
  Real.log (1 - mu + mu * Real.exp x) - mu * x - x ^ 2 / 8

private noncomputable def bernoulliLogGapDeriv (mu x : ℝ) : ℝ :=
  mu * Real.exp x / (1 - mu + mu * Real.exp x) - mu - x / 4

theorem hasDerivAt_bernoulliLogGap (mu x : ℝ)
    (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1) :
    HasDerivAt (bernoulliLogGap mu) (bernoulliLogGapDeriv mu x) x := by
  have hd : HasDerivAt (fun y : ℝ => 1 - mu + mu * Real.exp y)
      (mu * Real.exp x) x := by
    simpa using ((Real.hasDerivAt_exp x).const_mul mu).const_add (1 - mu)
  have h := ((hd.log (ne_of_gt (bernoulli_den_pos mu x hmu0 hmu1))).sub
    ((hasDerivAt_id x).const_mul mu)).sub
      (((hasDerivAt_id x).pow 2).div_const 8)
  convert h using 1
  · funext y; rfl
  · simp only [bernoulliLogGapDeriv, id_eq]
    norm_num
    ring

theorem hasDerivAt_bernoulliLogGapDeriv (mu x : ℝ)
    (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1) :
    HasDerivAt (bernoulliLogGapDeriv mu)
      ((mu * Real.exp x / (1 - mu + mu * Real.exp x)) *
        (1 - mu * Real.exp x / (1 - mu + mu * Real.exp x)) - 1 / 4) x := by
  have hd : HasDerivAt (fun y : ℝ => 1 - mu + mu * Real.exp y)
      (mu * Real.exp x) x := by
    simpa using ((Real.hasDerivAt_exp x).const_mul mu).const_add (1 - mu)
  have h := ((((Real.hasDerivAt_exp x).const_mul mu).div hd
    (ne_of_gt (bernoulli_den_pos mu x hmu0 hmu1))).sub_const mu).sub
      ((hasDerivAt_id x).div_const 4)
  convert h using 1
  · funext y; rfl
  · field_simp [ne_of_gt (bernoulli_den_pos mu x hmu0 hmu1)]

theorem bernoulliLogGap_nonpos (mu t : ℝ)
    (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1) : bernoulliLogGap mu t ≤ 0 := by
  have hd := hasDerivAt_bernoulliLogGap mu
  have hdiff : Differentiable ℝ (bernoulliLogGap mu) :=
    fun x => (hd x hmu0 hmu1).differentiableAt
  have hc : ConcaveOn ℝ Set.univ (bernoulliLogGap mu) := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (f' := bernoulliLogGapDeriv mu)
      (f'' := fun x => (mu * Real.exp x / (1 - mu + mu * Real.exp x)) *
        (1 - mu * Real.exp x / (1 - mu + mu * Real.exp x)) - 1 / 4)
      convex_univ hdiff.continuous.continuousOn
    · intro x _
      exact (hd x hmu0 hmu1).hasDerivWithinAt
    · intro x _
      exact (hasDerivAt_bernoulliLogGapDeriv mu x hmu0 hmu1).hasDerivWithinAt
    · intro x _
      nlinarith [sq_nonneg (mu * Real.exp x / (1 - mu + mu * Real.exp x) - 1 / 2)]
  have hz : bernoulliLogGap mu 0 = 0 := by simp [bernoulliLogGap]
  have hdz : HasDerivAt (bernoulliLogGap mu) 0 0 := by
    simpa [bernoulliLogGapDeriv] using hd 0 hmu0 hmu1
  rcases lt_trichotomy t 0 with ht | ht | ht
  · have hs := hc.le_slope_of_hasDerivAt (Set.mem_univ t) (Set.mem_univ 0) ht hdz
    rw [slope_def_field, hz] at hs
    have := (le_div_iff₀ (by linarith : (0 : ℝ) < 0 - t)).mp hs
    linarith
  · simpa [ht] using hz.le
  · have hs := hc.slope_le_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ t) ht hdz
    rw [slope_def_field, hz] at hs
    have := (div_le_iff₀ (by linarith : (0 : ℝ) < t - 0)).mp hs
    linarith

/-- The sharp Hoeffding MGF bound for a centered Bernoulli variable, for every
real tilt and every real success probability in the closed unit interval. -/
theorem bernoulli_centered_mgf_le (mu t : ℝ) (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1) :
    (1 - mu) * Real.exp (-t * mu) + mu * Real.exp (t * (1 - mu)) ≤
      Real.exp (t ^ 2 / 8) := by
  have hlog : Real.log (1 - mu + mu * Real.exp t) - mu * t ≤ t ^ 2 / 8 := by
    have := bernoulliLogGap_nonpos mu t hmu0 hmu1
    dsimp [bernoulliLogGap] at this
    linarith
  have h := Real.exp_le_exp.mpr hlog
  rw [Real.exp_sub, Real.exp_log (bernoulli_den_pos mu t hmu0 hmu1)] at h
  calc
    (1 - mu) * Real.exp (-t * mu) + mu * Real.exp (t * (1 - mu)) =
        (1 - mu + mu * Real.exp t) / Real.exp (mu * t) := by
      rw [show t * (1 - mu) = t + (-t * mu) by ring, Real.exp_add,
        show -t * mu = -(mu * t) by ring, Real.exp_neg]
      ring
    _ ≤ Real.exp (t ^ 2 / 8) := h

end NuSeal
