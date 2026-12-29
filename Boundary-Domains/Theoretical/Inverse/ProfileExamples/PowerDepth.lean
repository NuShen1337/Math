import Theoretical.Inverse.OrderWindow.ExactHeight

/-! # The logarithmic term dominates strictly on nontrivial powers of two -/

noncomputable section
namespace BoundaryDomains.Joint

open Filter Topology Real Clock
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {L : Curve}
  {F : Coeff} {z c C : ℝ} {d j Q : ℕ}

theorem power_height (L : Curve) (hj : 0 < j) :
    L.depthCost j < L.heightCost (2^j) := by
  have hp : 1 < 1 + (j:ℝ) := lt_add_of_pos_right _ (by positivity)
  have h₁ : 1+(j:ℝ)*log 2 ≤ 1+j := by
    apply add_le_add le_rfl
    exact mul_le_of_le_one_right (by positivity) (by
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
  rw [Curve.depthCost,Curve.heightCost,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  have := log_two_pos
  apply (rpow_lt_rpow_of_exponent_lt hp (show -(L.m+1) < -L.m by linarith)).trans_le
  exact rpow_le_rpow_of_nonpos (by positivity) h₁ (neg_nonpos.mpr L.m_positive.le)

theorem power_profile (L : Curve) (j : ℕ) :
    L.profile (11*2^j) = L.heightCost (2^j) := by
  rw [profile_multiple,weight_at_power]

end BoundaryDomains.Joint
