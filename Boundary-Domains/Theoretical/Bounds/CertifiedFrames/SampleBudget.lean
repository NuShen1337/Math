import Statement.Bounds.CertifiedFrames.RationalSamples

/-! # Finite sample indices for a prescribed absolute error -/

noncomputable section
namespace BoundaryDomains.Bounds.FrameCode

variable {d r n j N : ℕ} {x y : ℝ} {a b : Sample}

theorem tolerance_cast (n : ℕ) : (tolerance n : ℝ) = 1 / (n+1:ℝ) := by
  simp [tolerance]

theorem tolerance_pos (n : ℕ) : 0 < (tolerance n : ℝ) := by
  rw [tolerance_cast]
  positivity

theorem tolerance_one (n : ℕ) : (tolerance n : ℝ) ≤ 1 := by
  rw [tolerance_cast,div_le_iff₀ (by positivity)]
  simp

theorem refine_bound (K : ℚ) (n : ℕ) :
    (K : ℝ) * (tolerance (refineBy K n) : ℝ) ≤ (tolerance n : ℝ) := by
  have h : (K : ℝ) * (n+1:ℝ) ≤ refineBy K n := by
    have hq : K*(n+1:ℚ) ≤ ↑(refineBy K n) := Nat.le_ceil _
    exact_mod_cast hq
  rw [tolerance_cast,tolerance_cast,← mul_div_assoc,mul_one,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem sample_bounds (ha : Approximates a x) (n : ℕ) :
    |x| ≤ (firstBound a : ℝ) ∧ |(a n : ℝ)| ≤ (firstBound a : ℝ) + 1 := by
  have h : |x| ≤ (firstBound a : ℝ) := by
    rw [firstBound]
    push_cast
    calc
      _ = |(a 0 : ℝ) - (a 0 - x)| := by rw [sub_sub_cancel]
      _ ≤ _ := (abs_sub _ _).trans (add_le_add le_rfl ((ha 0).trans (tolerance_one 0)))
  refine ⟨h,?_⟩
  calc
    _ = |x + ((a n : ℝ) - x)| := by rw [add_sub_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h ((ha n).trans (tolerance_one n)))

theorem sample_difference (ha : Approximates a x) (hb : Approximates b y) :
    Approximates (difference a b) (x-y) := by
  intro n
  let k := refineBy 2 n
  change |(((a k - b k : ℚ) : ℝ) - (x-y))| ≤ _
  rw [Rat.cast_sub,sub_sub_sub_comm]
  have h := refine_bound 2 n
  norm_num at h
  exact (abs_sub _ _).trans ((add_le_add (ha k) (hb k)).trans (by dsimp [k]; linarith))

end BoundaryDomains.Bounds.FrameCode
