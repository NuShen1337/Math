import Theoretical.Inverse.JointCosts.CostScale
import Paper.Inverse.ClockWindow.ClockValuation
import Theoretical.Inverse.IntegerLevels.WindowInterpolation
import Paper.Inverse.Neutral.FiniteClock

/-! # Combining height and depth at one order -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock
open scoped Classical

variable {V J W U : Type} [Fintype V] [Fintype W] [Fintype U] [Fintype J]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k Q : ℕ}

theorem clock_window_lower (L : Curve) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ d : ℕ, 0 < d →
      price .complex (neutral L.p L.q) d t = 0 → b*L.window d ≤ t := by
  obtain ⟨c,hc,hh⟩ := clock_lower L.hq L.hp
  have hc' := L.c_pos
  have hl := L.floorCoeff_pos
  let b := min (c^L.m) (L.c*L.floorCoeff/20)
  have hb : 0 < b := lt_min (Real.rpow_pos_of_pos hc _) (by positivity)
  refine ⟨b,hb,?_⟩
  filter_upwards [positive,hh] with t ht he d hd h
  rw [Curve.window,mul_max_of_nonneg _ _ hb.le]
  apply max_le
  · apply le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (L.height_positive d).le)
    apply (scaled_power L.m_positive ht (one_log hd) hc).mpr
    have hh' := he .complex d hd h
    rw [exponent_eq L] at hh'
    linarith
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (L.depth_positive _).le).trans
    (clock_depth L hd ht.le h)

end BoundaryDomains.Joint
