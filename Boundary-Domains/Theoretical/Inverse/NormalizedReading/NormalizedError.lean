import Theoretical.Inverse.NormalizedReading.WeightComparison
import Theoretical.Inverse.LocalEstimates.SquareErrors
import Theoretical.Inverse.Estimates.GaugeSum

/-! # All three normalized estimates from local rank and mean-square allowances -/

noncomputable section
namespace BoundaryDomains.Gauge

open Matrix Bounds
open scoped Matrix Matrix.Norms.L2Operator

variable {d k c m n : ℕ} {z : ℝ}

theorem split_estimate {Y : Block ℂ m n} (hd : 0 < d) (hz : 0 ≤ z)
    (h : small (localAllowance .split d z hz c) k Y) :
    Estimate .separate d z (c/d) k Y := by
  obtain ⟨R,hr,hb⟩ := h
  exact ⟨R,hr,hb.trans (linear_weight hd k c z)⟩

theorem strict_estimate {Y : Block ℂ m n} (hd : 0 < d)
    (h : small (localAllowance .split d 0 le_rfl c) k Y) :
    Estimate .rank d 0 (c/d) k Y := by
  obtain ⟨R,hr,hb⟩ := split_estimate hd le_rfl h
  rw [mul_zero] at hr
  have hs := sub_eq_zero.mp (norm_le_zero_iff.mp hr)
  have hm : (0:ℝ) ≤ (c:ℝ)/d := by positivity
  rw [hs]
  simpa only [Estimate,weight,fraction,zero_add,Real.sq_sqrt hm] using hb

theorem mean_estimate {Y : Block ℂ m n} (hd : 0 < d) (hz : 0 ≤ z)
    (h : small (localAllowance .meanSquare d z hz c) k Y) :
    Estimate .frobenius d z (c/d) k Y := by
  exact LE.le.trans h (square_weight hd hz k c)

theorem normalized_error {X Y : Block ℂ m n} (hd : 0 < d) (hz : 0 ≤ z)
    (he : ∀ a, Permits (localAllowance a d z hz c) 25670 →
      Near (localAllowance a d z hz c) k X Y)
    (g : Kind) (hr : g=.rank → z=0) (hs : g=.separate → z ≤ 1/2^102) :
    Estimate g d z (c/d) k (X-Y) := by
  cases g with
  | rank =>
    have h := hr rfl
    subst z
    exact strict_estimate hd (he .split (by simp [Permits,localAllowance]))
  | frobenius => exact mean_estimate hd hz (he .meanSquare (by simp [Permits,localAllowance]))
  | separate =>
    have h := hs rfl
    apply split_estimate hd hz
    apply he
    simp only [Permits,localAllowance,Nat.cast_ofNat]
    intro _
    linarith

theorem coefficient_estimate {X Y : Block ℂ m n} {L : ℝ} (hd : 0 < d)
    (hz : 0 ≤ z) (g : Kind) (hr : g=.rank → z=0) (hs : g=.separate → z ≤ 1/2^102)
    (he : ∀ a, Permits (localAllowance a d z hz c) 25670 →
      Near (localAllowance a d z hz c) k X Y) (hk : (k:ℝ) ≤ L) :
    Estimate g d z (c/d) L (X-Y) := by
  exact (normalized_error hd hz he g hr hs).weaken (by positivity) hz (by positivity) hk

end BoundaryDomains.Gauge
