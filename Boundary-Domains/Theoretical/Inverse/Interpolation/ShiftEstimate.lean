import Theoretical.Inverse.Interpolation.RampTransition
import Theoretical.Inverse.Potential.LeadFraction

/-! # Comparison of a fractional step with the next interpolated value -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem interpolate_mem (j : ℕ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    L.interpolate j x ∈ Set.Icc (0:ℝ) 1 :=
  L.chord_input j hx.1 hx.2

theorem interpolate_step (j : ℕ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    L.interpolate (j+1) x ≤ L.slow (L.interpolate j x) ∧
    L.slow (L.interpolate j x) ≤ L.interpolate (j+1) x +
      (1-x)*(L.stepAt j-L.stepAt (j+1)) := by
  refine ⟨L.chord j hx.1 hx.2,?_⟩
  have he : L.levelAt (j+1) ≤ L.interpolate j x := by
    rw [L.level_step,interpolate]
    exact sub_le_sub_left (mul_le_of_le_one_left (L.step_pos j).le hx.2) _
  have hh := (L.slow_diff (L.level_closed (j+1)) (L.interpolate_mem j hx) he).2
  rw [← L.level_next (j+1),L.level_step (j+1)] at hh
  unfold interpolate at hh ⊢
  linarith only [hh,L.level_step j]

theorem ramp_error {k : ℕ} (hk : 0 < k) (j : ℕ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |L.slow (L.interpolate j (ramp k j*x))-L.interpolate (j+1) (ramp k (j+1)*x)| ≤
      L.shiftBound*L.depthCost k := by
  rcases le_or_gt (2*(j+1)) k with h|h
  · simp only [ramp_zero h,ramp_zero (show 2*j ≤ k by omega),zero_mul,interpolate,
      sub_zero,← L.level_next,sub_self,abs_zero]
    exact mul_nonneg L.shift_positive.le (L.depth_positive k).le
  have hn := (ramp_range k j)
  have hr := (ramp_slope hk j).1
  have hu := (L.step_pos (j+1)).le
  have hv := sub_nonneg.mpr (L.step_decreasing (Nat.le_succ j))
  have hw : ramp k j*x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hn.1 hx.1,(mul_le_of_le_one_left hx.1 hn.2).trans hx.2⟩
  obtain ⟨hl,hh⟩ := L.interpolate_step j hw
  have h₁ := mul_nonneg (mul_nonneg hr hx.1) hu
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hr hx.2) hu
  have h₃ := mul_nonneg hw.1 hv
  simp only [interpolate] at hl hh ⊢
  rw [abs_of_nonneg (by linarith only [hl,h₁])]
  exact le_trans (by linarith only [hh,h₂,h₃]) (L.shift_rate hk j h)

end BoundaryDomains.Clock.Curve
