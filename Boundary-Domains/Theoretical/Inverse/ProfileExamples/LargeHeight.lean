import Theoretical.Inverse.ProfileExamples.OrderFactors

/-! # An explicit crossover at every exponent of size at least eight -/

noncomputable section
namespace BoundaryDomains.Joint

open Filter Topology Real Clock
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {L : Curve}
  {F : Coeff} {z c C : ℝ} {d j Q : ℕ}

theorem sparse_height (L : Curve) (hj : 8 ≤ j) :
    L.heightCost (2^j * (2^(j^3)+1)) < L.depthCost j := by
  have hj' : 8 ≤ (j:ℝ) := by exact_mod_cast hj
  have h₁ : (1+(j:ℝ))^2 < 1+log ((2^j * (2^(j^3)+1) : ℕ):ℝ) := by
    have hj₂ : 8*(j:ℝ) ≤ (j:ℝ)^2 := by nlinarith
    have hj₃ : 8*(j:ℝ)^2 ≤ (j:ℝ)^3 := by
      linarith [mul_le_mul_of_nonneg_right hj' (sq_nonneg (j:ℝ))]
    linarith [cubic_log_floor j]
  unfold Curve.heightCost Curve.depthCost
  apply (rpow_lt_rpow_of_neg (by positivity) h₁ (neg_neg_of_pos L.m_positive)).trans_le
  rw [← rpow_natCast_mul (by positivity)]
  exact rpow_le_rpow_of_exponent_le (by simp) (by norm_num; linarith [L.m_gt])

theorem sparse_profile (L : Curve) (hj : 8 ≤ j) :
    L.profile (11*(2^j * (2^(j^3)+1))) = L.depthCost j := by
  rw [profile_multiple,Curve.window,sparse_valuation (by omega),max_eq_right]
  exact (sparse_height L hj).le

end BoundaryDomains.Joint
