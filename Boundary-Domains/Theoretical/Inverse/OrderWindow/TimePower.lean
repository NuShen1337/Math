import Theoretical.Inverse.OrderWindow.ExactHeight
import Statement.Inverse.JointCosts.ProfileData

/-! # Inverting the two scale inequalities -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock
open scoped Classical

variable {V J W U : Type} [Fintype V] [Fintype W] [Fintype U] [Fintype J]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k Q : ℕ}

theorem scaled_test (ha : 0 < a) (ht : 0 < t) (hs : 0 < s) (hb : 0 < b) :
    b*s^(-a) ≤ t ↔ b^(a⁻¹)*t^(-a⁻¹) ≤ s := by
  have hh := scaled_power ha ht hs (Real.rpow_pos_of_pos hb a⁻¹)
  rwa [Real.rpow_inv_rpow hb.le ha.ne'] at hh

theorem time_exponent (L : Curve) :
    periodExponent (exponent L.p L.q) = (L.m+1)⁻¹ := by
  have h := L.m_positive
  rw [periodExponent,exponent_eq]
  field_simp

theorem height_iff (L : Curve) (ht : 0 < t) (hd : 0 < d) (hb : 0 < b) :
    b*L.heightCost d ≤ t ↔ b^(L.m⁻¹)*t^(-L.m⁻¹) ≤ 1+log d :=
  scaled_test L.m_positive ht (one_log hd) hb

theorem depth_iff (L : Curve) (ht : 0 < t) (k : ℕ) (hb : 0 < b) :
    b*L.depthCost k ≤ t ↔ b^((L.m+1)⁻¹)*t^(-(L.m+1)⁻¹) ≤ 1+k :=
  scaled_test (by have := L.m_positive; positivity) ht (by positivity) hb

theorem absorb_one (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ z : ℝ in 𝓝[>] 0, 2 ≤ b^a * z^(-a) := by
  filter_upwards [(tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr ha)).eventually
    (eventually_ge_atTop (2/b^a))] with z hz
  exact (div_le_iff₀' (by positivity)).mp hz

theorem grows (ha : 0 < a) :
    ∀ᶠ z : ℝ in 𝓝[>] 0, 1 ≤ z^(-a) :=
  (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr ha)).eventually (eventually_ge_atTop 1)

end BoundaryDomains.Joint
