import Theoretical.Bounds.CertifiedFrames.SampleBudget

/-! # A uniform product estimate using only the coarsest sample to bound the inputs -/

noncomputable section
namespace BoundaryDomains.Bounds.FrameCode

variable {d r n j N : ℕ} {x y : ℝ} {a b : Sample}

theorem sample_product (ha : Approximates a x) (hb : Approximates b y) :
    Approximates (product a b) (x*y) := by
  intro n
  let K := firstBound a + firstBound b + 1
  let k := refineBy K n
  change |(((a k * b k : ℚ) : ℝ) - x*y)| ≤ _
  rw [Rat.cast_mul,show (a k : ℝ)*b k-x*y = (a k - x)*(b k : ℝ) + x*(b k - y) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have h₁ := mul_le_mul (ha k) (sample_bounds hb k).2
    (abs_nonneg _) (tolerance_pos k).le
  have h₂ := mul_le_mul (sample_bounds ha k).1 (hb k) (abs_nonneg _)
    ((abs_nonneg _).trans (sample_bounds ha k).1)
  refine (add_le_add h₁ h₂).trans ((le_of_eq ?_).trans (refine_bound K n))
  change _ = (K : ℝ) * (tolerance k : ℝ)
  unfold K
  push_cast
  ring

end BoundaryDomains.Bounds.FrameCode
