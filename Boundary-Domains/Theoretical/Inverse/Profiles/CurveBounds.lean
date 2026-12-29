import Statement.Inverse.Profiles.CurveData
import Theoretical.Inverse.Clocks.ClockScale

/-! # Bounds for the two rational exponents and the clock constants -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem b_pos : 0 < L.b :=
  (clock_constants L.hq L.hp.le).1

theorem gamma_gt : 1 < L.γ :=
  (scale_bounds L.hq L.hp).1

theorem gamma_pos : 0 < L.γ :=
  zero_lt_one.trans L.gamma_gt

theorem delta_pos : 0 < L.δ :=
  inv_pos.mpr L.gamma_pos

theorem delta_lt : L.δ < 1 :=
  inv_lt_one_of_one_lt₀ L.gamma_gt

theorem gamma_delta : L.γ*L.δ = 1 :=
  mul_inv_cancel₀ L.gamma_pos.ne'

theorem b_small : L.b ≤ 1/64 := by
  have hp : (2:ℝ) ≤ L.p := by exact_mod_cast (Nat.succ_le_succ L.hq |>.trans L.hp)
  exact one_div_le_one_div_of_le (by norm_num) (by linarith : (64:ℝ) ≤ 32*L.p)

theorem a_large : 63/64 ≤ L.a := by
  rw [a]
  linarith [L.b_small]

theorem a_pos : 0 < L.a := by linarith [L.a_large]

theorem c_pos : 0 < L.c :=
  mul_pos (by norm_num) L.b_pos

theorem b_gamma : L.b*L.γ ≤ 1/32 := by
  have hq : (1:ℝ) ≤ L.q := by exact_mod_cast L.hq
  have hq' : 0 < (L.q:ℝ) := by linarith
  have hp : 0 < (L.p:ℝ) := by exact_mod_cast L.hq.trans L.hp
  rw [b,stepSize,γ]
  field_simp
  linarith

theorem c_gamma : L.c*L.γ < L.a := by
  rw [c]
  linarith [L.a_large,L.b_gamma]

theorem slope_pos : L.c < L.a*L.δ := by
  rw [δ,← div_eq_mul_inv]
  exact (lt_div_iff₀ L.gamma_pos).mpr L.c_gamma

theorem curvature : 2*L.b ≤ L.a*L.δ*(1-L.δ) := by
  have hp : (2:ℝ) ≤ L.p := by
    have := L.hq
    have := L.hp
    exact_mod_cast (show 2 ≤ L.p by omega)
  have hq : (1:ℝ) ≤ L.q := by exact_mod_cast L.hq
  have h : (L.q:ℝ)+1 ≤ L.p := by exact_mod_cast L.hp
  have hu : (0:ℝ) < L.p := by linarith
  have he : 16*L.b ≤ L.δ*(1-L.δ) := by
    rw [δ,γ,inv_div,b,stepSize]
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr h)]
  rw [mul_assoc]
  exact (show 2*L.b ≤ L.a*(16*L.b) by nlinarith [L.b_pos,L.a_large]).trans
    (mul_le_mul_of_nonneg_left he L.a_pos.le)

end BoundaryDomains.Clock.Curve
