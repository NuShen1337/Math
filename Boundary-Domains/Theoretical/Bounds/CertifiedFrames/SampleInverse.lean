import Theoretical.Bounds.CertifiedFrames.SampleBudget

/-! # Positive pivots supply an explicit accuracy schedule for reciprocals -/

noncomputable section
namespace BoundaryDomains.Bounds.FrameCode

variable {d r n j N : ℕ} {x y : ℝ} {a b : Sample}

theorem lower_le (ha : Approximates a x) (j : ℕ) : (lower a j : ℝ) ≤ x := by
  rw [lower,Rat.cast_sub]
  linarith [(abs_le.mp (ha j)).2]

theorem lower_pos (ha : Approximates a x) (hx : 0 < x) :
    ∃ j, 0 < lower a j := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2/x)
  rw [div_lt_iff₀ hx] at hn
  have h : 2*(tolerance n : ℝ) < x := by
    rw [tolerance_cast,← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith
  refine ⟨n,Rat.cast_pos (K := ℝ) |>.mp ?_⟩
  rw [lower,Rat.cast_sub]
  linarith [(abs_le.mp (ha n)).1]

theorem sample_reciprocal (ha : Approximates a x) (hj : 0 < lower a j) :
    Approximates (reciprocal a j) x⁻¹ := by
  intro n
  let L := lower a j
  let k := refineBy (L^2)⁻¹ n
  let y : ℝ := max (L:ℝ) (a k : ℝ)
  have hl : 0 < (L:ℝ) := by exact_mod_cast hj
  have hx : (L:ℝ) ≤ x := lower_le ha j
  have hy : (L:ℝ) ≤ y := le_max_left _ _
  have hx' := lt_of_lt_of_le hl hx
  have hy' := lt_of_lt_of_le hl hy
  have hd : (L:ℝ)^2 ≤ y*x := by
    rw [pow_two]
    exact mul_le_mul hy hx hl.le hy'.le
  have he : |x-y| ≤ (tolerance k : ℝ) := by
    rcases le_total (L:ℝ) (a k : ℝ) with h|h
    · rw [show y = (a k : ℝ) from max_eq_right h,abs_sub_comm]
      exact ha k
    rw [show y = (L:ℝ) from max_eq_left h,abs_of_nonneg (sub_nonneg.mpr hx)]
    linarith [(abs_le.mp (ha k)).1]
  change |(((max L (a k))⁻¹ : ℚ) : ℝ) - x⁻¹| ≤ _
  rw [Rat.cast_inv,Rat.cast_max]
  change |y⁻¹-x⁻¹| ≤ _
  rw [show y⁻¹-x⁻¹=(x-y)/(y*x) by field_simp,abs_div,abs_of_pos (mul_pos hy' hx')]
  refine (div_le_div₀ (tolerance_pos k).le he (by positivity) hd).trans ?_
  have h := refine_bound (L^2)⁻¹ n
  rw [Rat.cast_inv,Rat.cast_pow,inv_mul_eq_div] at h
  exact h

end BoundaryDomains.Bounds.FrameCode
