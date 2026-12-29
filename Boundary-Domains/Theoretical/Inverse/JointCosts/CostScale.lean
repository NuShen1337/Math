import Theoretical.Inverse.JointCosts.SmallWindows
import Theoretical.Inverse.PowerLaw.LevelRates
import Theoretical.Inverse.RationalPath.UpperSteps

/-! # Power inversion for the two independent obstructions -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock
open scoped Classical

variable {V J W U : Type} [Fintype V] [Fintype W] [Fintype U] [Fintype J]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k Q : ℕ}

theorem exponent_eq (L : Curve) : exponent L.p L.q = L.m⁻¹ := by
  rw [Curve.m,inv_inv]
  rfl

theorem power_test (ha : 0 < a) (ht : 0 < t) (hs : 0 < s) :
    s^(-a) ≤ t ↔ t^(-a⁻¹) ≤ s := by
  have hi := inv_pos.mpr ha
  constructor
  · intro h
    have hh := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hs _) h (neg_nonpos.mpr hi.le)
    rwa [← Real.rpow_mul hs.le,neg_mul_neg,mul_inv_cancel₀ ha.ne',Real.rpow_one] at hh
  intro h
  have hh := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos ht _) h (neg_nonpos.mpr ha.le)
  rwa [← Real.rpow_mul ht.le,neg_mul_neg,inv_mul_cancel₀ ha.ne',Real.rpow_one] at hh

theorem scaled_power (ha : 0 < a) (ht : 0 < t) (hs : 0 < s) (hb : 0 < b) :
    b^a*s^(-a) ≤ t ↔ b*t^(-a⁻¹) ≤ s := by
  rw [← le_div_iff₀' hb,← power_test ha ht (div_pos hs hb),
    Real.div_rpow hs.le hb.le,div_eq_mul_inv,← Real.rpow_neg hb.le,neg_neg,mul_comm]

theorem one_log (hd : 0 < d) : 0 < 1+log d :=
  add_pos_of_pos_of_nonneg one_pos (log_nonneg (by exact_mod_cast hd))

theorem height_test (L : Curve) (ht : 0 < t) (hd : 0 < d) :
    L.heightCost d ≤ t ↔ t^(-exponent L.p L.q) ≤ 1+log d := by
  rw [exponent_eq,Curve.heightCost,power_test L.m_positive ht (one_log hd)]

end BoundaryDomains.Joint
