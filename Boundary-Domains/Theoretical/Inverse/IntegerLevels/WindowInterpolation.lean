import Theoretical.Inverse.IntegerLevels.PhaseParent
import Theoretical.Inverse.PowerLaw.LogFactor
import Statement.Inverse.Neutral.Switchboard

/-! # Dimension and valuation estimates for all the input positions -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem window_positive (d : ℕ) : 0 < L.window d :=
  (L.height_positive d).trans_le (le_max_left _ _)

theorem round_positive : 0 < L.roundBound := by
  have h₁ := L.c_pos
  have h₂ := L.ceiling_pos
  have h₃ := L.m_positive
  unfold roundBound
  positivity

theorem allowance_one : 1 ≤ L.allowance := by
  exact le_add_of_nonneg_left (add_nonneg L.shift_positive.le L.round_positive.le)

theorem round_rate {j : ℕ} (h : 2^j ≤ d) :
    4*L.stepAt j*2^j/d ≤ L.roundBound * L.heightCost d := by
  have hl := mul_le_mul_of_nonneg_right (L.step_rates j).2
    (show (0:ℝ) ≤ 2^j/d by positivity)
  have hh := mul_le_mul_of_nonneg_left (L.unscale h) (mul_nonneg L.c_pos.le L.ceiling_pos.le)
  rw [roundBound]
  simp only [div_eq_mul_inv] at hl hh ⊢
  linarith only [hl,hh]

theorem point_mem {i : ℕ} (hi : 0 < i) (hu : i ≤ d) :
    L.point d i ∈ Set.Icc (0:ℝ) 1 :=
  L.interpolate_mem _ (position_mem hi hu)

theorem parent_error {i : ℕ} (hi : 0 < i) (hu : i ≤ d) :
    |L.point d ((i+1)/2) - L.slow (L.point d i)| ≤ L.allowance * L.window d := by
  have hw := L.window_positive d
  rcases eq_zero_or_pos (d.factorization 2) with he|hk
  · have hh : 1 ≤ L.window d := by
      simpa only [window,he,depthCost,Nat.cast_zero,add_zero,Real.one_rpow] using
        (le_max_right (L.heightCost d) (L.depthCost (d.factorization 2)))
    have ha := L.point_mem (parent_position hi).1 ((parent_position hi).2.1.trans hu)
    have hb := L.slow_interval (L.point_mem hi hu)
    exact le_trans (abs_le.mpr ⟨by linarith [ha.1,hb.2],by linarith [ha.2,hb.1]⟩)
      (one_le_mul_of_one_le_of_one_le L.allowance_one hh)
  have ha := (L.round_parent hi hu hk).trans (L.round_rate (height_power hi hu))
  have hb := L.ramp_error hk (height d i) (fraction_mem hi hu)
  rw [abs_sub_comm] at hb
  have hh := (abs_sub_le _ _ _).trans (add_le_add ha hb)
  apply hh.trans
  have h₁ := mul_le_mul_of_nonneg_left (show L.heightCost d ≤ L.window d from le_max_left _ _)
    L.round_positive.le
  have h₂ := mul_le_mul_of_nonneg_left (show L.depthCost (d.factorization 2) ≤ L.window d
    from le_max_right _ _) L.shift_positive.le
  rw [allowance]
  linarith only [h₁,h₂,hw]

theorem input_mem (i : Fin d) : L.inputValues d i ∈ Set.Icc (0:ℝ) 1 :=
  L.point_mem (Nat.succ_pos i.val) i.isLt

theorem high_one (i : Fin d) : L.inputValues d (high i) = 1 := by
  have he := height_large (Nat.succ_pos (high i).val) (high i).isLt
    (by simp only [high]; omega)
  rw [inputValues,point,position,he,ramp_zero (by omega),zero_mul,interpolate,zero_mul,
    sub_zero,L.level_zero]

theorem low_error (i : Fin d) :
    |L.inputValues d (low i) - L.slow (L.inputValues d i)| ≤ L.allowance * L.window d := by
  have hh := L.parent_error (Nat.succ_pos i.val) i.isLt
  rw [show (i.val+1+1)/2 = (low i).val+1 by simp only [low]; omega] at hh
  exact hh

end BoundaryDomains.Clock.Curve
