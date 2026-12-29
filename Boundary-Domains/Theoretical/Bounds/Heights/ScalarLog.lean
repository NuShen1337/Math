import Statement.Bounds.Spectra.LogData

/-! # Estimates for a single positive eigenvalue -/

noncomputable section
namespace BoundaryDomains.Bounds.LogPotential

open Filter Real Topology
open scoped Classical

variable {x y s t : ℝ}

theorem log_two : 0 < log 2 :=
  log_pos (by norm_num)

theorem between (hs : 0 < s) (hx : 0 ≤ x) : kernel s x ∈ Set.Icc (0:ℝ) 1 := by
  have hp : 0 < x+s := by positivity
  constructor
  · exact div_nonneg (log_nonneg ((one_le_div hp).mpr (by linarith))) log_two.le
  · exact (div_le_one log_two).mpr (log_le_log (by positivity)
      ((div_le_iff₀ hp).mpr (by linarith)))

theorem at_zero (hs : 0 < s) : kernel s 0 = 1 := by
  unfold kernel
  rw [zero_add,zero_add,mul_div_cancel_right₀ _ hs.ne',div_self log_two.ne']

theorem decreasing (hs : 0 < s) (hx : 0 ≤ x) (hxy : x ≤ y) :
    kernel s y ≤ kernel s x := by
  have hy := hx.trans hxy
  apply div_le_div_of_nonneg_right _ log_two.le
  exact log_le_log (by positivity) ((div_le_div_iff₀ (by positivity) (by positivity)).mpr
    (by nlinarith))

theorem log_over_e (hx : 0 < x) : log x ≤ x / exp 1 := by
  have h := log_le_sub_one_of_pos (show 0 < x / exp 1 by positivity)
  rw [log_div hx.ne' (exp_pos 1).ne',log_exp] at h
  linarith

theorem kernel_tail (hs : 0 < s) (hx : 0 < x) :
    kernel s x ≤ s / (x*log 2) := by
  rw [kernel,show s/(x*log 2) = (s/x)/log 2 by ring]
  apply div_le_div_of_nonneg_right _ log_two.le
  calc
    log ((x+2*s)/(x+s)) ≤ (x+2*s)/(x+s)-1 := log_le_sub_one_of_pos (by positivity)
    _ = s/(x+s) := by field_simp; ring
    _ ≤ s/x := div_le_div_of_nonneg_left hs.le hx (by linarith)

/-- Volume III, Lemma 14.2. The constant is uniform down to the first nonzero eigenvalue. -/
theorem scalar_bound (hx : 0 < x) (hs : 0 < s) (hs' : s < 1) :
    kernel s x * log (1/s) ≤ loss x + 1 / (exp 1 * log 2) := by
  obtain ⟨h0,h1⟩ := between hs hx.le
  have ht := log_two
  have hnon : 0 ≤ log (1/s) := log_nonneg ((one_le_div hs).mpr hs'.le)
  by_cases h : x ≤ s
  · refine (mul_le_of_le_one_left hnon h1).trans ?_
    have he : log (1/s) ≤ -log x := by
      rw [one_div,log_inv]
      exact neg_le_neg (log_le_log hx h)
    exact he.trans ((le_max_right _ _).trans (le_add_of_nonneg_right (by positivity)))
  · have hu : 0 ≤ log (x/s) := log_nonneg ((one_le_div hs).mpr (le_of_not_ge h))
    have he : log (1/s) = -log x + log (x/s) := by
      rw [one_div,log_inv,log_div hx.ne' hs.ne']
      ring
    rw [he,mul_add]
    refine add_le_add ?_ ?_
    · exact (mul_le_mul_of_nonneg_left (le_max_right 0 _) h0).trans
        (mul_le_of_le_one_left (le_max_left _ _) h1)
    · refine (mul_le_mul (kernel_tail hs hx) (log_over_e (by positivity)) hu (by positivity)).trans_eq ?_
      field_simp

end BoundaryDomains.Bounds.LogPotential
