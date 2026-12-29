import Theoretical.Inverse.IntegerLevels.PhaseFraction
import Theoretical.Inverse.Interpolation.ShiftEstimate

/-! # Rounding to the parent index, including the repeated-level case -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem round_parent {i : ℕ} (hi : 0 < i) (hu : i ≤ d) (hk : 0 < d.factorization 2) :
    |L.point d ((i+1)/2) - L.interpolate (height d i+1)
      (ramp (d.factorization 2) (height d i+1)*fraction d i (height d i))| ≤
      4*L.stepAt (height d i)*2^(height d i)/d := by
  let j := height d i
  have hm := L.step_decreasing (Nat.le_succ j)
  have hn := (L.step_pos j).le
  have hn' := (L.step_pos (j+1)).le
  have hp : 0 ≤ (2:ℝ)^j/d := by positivity
  have hb := mul_nonneg hp hn
  rw [point,position]
  rcases parent_height hi hu with he|he
  · obtain ⟨hx,hy⟩ := stall_rounding hi hu he
    have ha := (fraction_mem hi hu).1
    have hw := (fraction_mem (parent_position hi).1 ((parent_position hi).2.1.trans hu)).2
    have hf := stall_depth hi hu he
    rw [he] at hw
    rw [he,ramp_one hk hf,ramp_one hk (hf.trans (Nat.le_succ _)),one_mul,one_mul,
      interpolate,interpolate,L.level_step]
    have h₁ := mul_le_mul hx hm hn' (by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hy hn
    have h₃ := mul_nonneg (sub_nonneg.mpr hw) hn
    have h₄ := mul_nonneg ha hn'
    simp only [div_eq_mul_inv] at h₁ h₂ hb ⊢
    apply abs_le.mpr
    dsimp only [j] at *
    constructor <;> linarith only [h₁,h₂,h₃,h₄,hb]
  · obtain ⟨hx,hy⟩ := parent_rounding hi hu j
    have hw := ramp_range (d.factorization 2) (j+1)
    have h₁ := mul_nonneg (mul_nonneg hw.1 hx) hn'
    have h₂ := mul_le_mul ((mul_le_of_le_one_left hx hw.2).trans hy) hm hn' (by positivity)
    rw [he,interpolate,interpolate]
    simp only [div_eq_mul_inv] at h₂ hb ⊢
    apply abs_le.mpr
    dsimp only [j] at *
    constructor <;> linarith only [h₁,h₂,hb]

end BoundaryDomains.Clock.Curve
