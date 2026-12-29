import Theoretical.Inverse.PowerLaw.SlopeInverse

/-! # Uniform positive lower and upper speeds in the transformed coordinate -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem pace_pos : 0 < L.pace := by
  exact mul_pos (sub_pos.mpr L.delta_lt)
    (mul_pos (mul_pos (by norm_num) L.c_pos) L.gamma_pos)

theorem amplitude_speed (j : ℕ) :
    L.pace ≤ L.amplitude (j+1)-L.amplitude j ∧
      L.amplitude (j+1)-L.amplitude j ≤ L.speedLimit := by
  obtain ⟨x,hx,he⟩ := L.increment j
  have hx' := (L.order_mem (j+1)).1.trans hx.1
  have hp := sub_pos.mpr L.delta_lt
  have hd : 0 < L.gapFactor x := Real.rpow_pos_of_pos hx' _
  have hc := L.c_pos
  have hg := L.gamma_pos
  have ha := L.a_pos
  constructor
  · apply le_of_mul_le_mul_right _ hd
    rw [he,pace,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (L.factor_mono hx'.le hx.2.le)
        (by positivity : 0 ≤ 7/8*L.c*L.γ)).trans (L.step_loss j)) hp.le
  · rw [speedLimit,le_div_iff₀ ha]
    apply le_of_mul_le_mul_right _ hd
    have hk := L.increment_factor (L.order_mem j).1
      (by linarith [(L.order_mem j).1,L.step_ratio j,hx.1] : L.orderAt j / 2 ≤ x)
    have hn := mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ (1-L.δ)*L.γ*L.c)
    linarith only [congrArg (fun z => z*L.a) he,hn,
      mul_le_mul_of_nonneg_left (L.step_shrink j) hp.le]

theorem floor_pos : 0 < L.ampFloor := by
  exact lt_min zero_lt_one L.pace_pos

theorem roof_pos : 0 < L.ampRoof := by
  exact zero_lt_one.trans_le (le_max_left _ _)

theorem amplitude_start : L.amplitude 0 = 1 := by
  simp [amplitude,orderAt,level_zero,L.site_one]

theorem amplitude_linear (j : ℕ) :
    L.ampFloor*(1+j) ≤ L.amplitude j ∧ L.amplitude j ≤ L.ampRoof*(1+j) := by
  induction j with
  | zero =>
    simp only [amplitude_start,Nat.cast_zero,add_zero,mul_one]
    exact ⟨min_le_left _ _,le_max_left _ _⟩
  | succ j ih =>
    obtain ⟨hl,hu⟩ := L.amplitude_speed j
    rw [Nat.cast_succ]
    constructor
    · linarith only [hl,ih.1,show L.ampFloor ≤ L.pace from min_le_right _ _]
    · linarith only [hu,ih.2,show L.speedLimit ≤ L.ampRoof from le_max_right _ _]

end BoundaryDomains.Clock.Curve
