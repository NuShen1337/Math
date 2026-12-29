import Theoretical.Inverse.Profiles.ArcTangent
import Theoretical.Inverse.Profiles.ChordSlope

/-! # The positive drift and the secant bound along the pencil -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem drift_positive (ht : t ≤ 1) (hr : r ∈ Set.Ioc (0:ℝ) 1) :
    0 < L.drift t r := by
  have he := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr.1 hr.2
    (sub_nonpos.mpr L.delta_lt.le)
  exact sub_pos.mpr (((mul_le_of_le_one_left L.c_pos.le ht).trans_lt L.slope_pos).trans_le
    (le_mul_of_one_le_right (mul_nonneg L.a_pos.le L.delta_pos.le) he))

theorem gap_strict (ht : t ≤ 1) : StrictMonoOn (L.gap t) (Set.Icc 0 1) := by
  intro x hx y hy h
  have hh := mul_le_mul_of_nonneg_left (L.power_grow hx.1 h.le hy.2) L.a_pos.le
  have ht' := mul_lt_mul_of_pos_right ((mul_le_of_le_one_left L.c_pos.le ht).trans_lt
    L.slope_pos) (sub_pos.mpr h)
  unfold gap
  linarith

theorem steep_base (hr : r ∈ Set.Icc (0:ℝ) 1) : 0 < L.a-L.c*L.ratio r :=
  sub_pos.mpr ((mul_le_mul_of_nonneg_left (L.ratio_bounds hr).2 L.c_pos.le).trans_lt
    L.c_gamma)

theorem steep_pos (hr : r ∈ Set.Icc (0:ℝ) 1) : 0 < L.steep r :=
  div_pos (L.ratio_pos hr) (L.steep_base hr)

theorem gap_slope (ht : t ≤ 1) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hw : w ∈ Set.Icc (0:ℝ) 1) (hn : w ≠ r) :
    (L.steep r)⁻¹ ≤ (L.gap t w-L.gap t r)/(w-r) := by
  have hh := mul_le_mul_of_nonneg_left (L.power_secant hr hw hn) L.a_pos.le
  have hc := mul_le_of_le_one_left L.c_pos.le ht
  rw [steep,inv_div,sub_div,mul_div_cancel_right₀ _ (L.ratio_pos hr).ne',
    div_eq_mul_inv L.a]
  have he : (L.gap t w-L.gap t r)/(w-r) = L.a*((w^L.δ-r^L.δ)/(w-r))-t*L.c := by
    unfold gap
    field_simp [sub_ne_zero.mpr hn]
    ring
  rw [he]
  exact sub_le_sub hh hc

theorem quotient_bounds (ht : t ≤ 1) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hw : w ∈ Set.Icc (0:ℝ) 1) : 0 ≤ L.quotient t r w ∧ L.quotient t r w ≤ L.steep r := by
  by_cases h : w = r
  · simp [h,quotient,(L.steep_pos hr).le]
  have hu := L.gap_slope ht hr hw h
  have hn := (inv_pos.mpr (L.steep_pos hr)).trans_le hu
  rw [quotient,← inv_div]
  exact ⟨(inv_pos.mpr hn).le,(inv_le_iff_one_le_mul₀ hn).mpr
    (by simpa [mul_comm] using (inv_le_iff_one_le_mul₀ (L.steep_pos hr)).mp hu)⟩

end BoundaryDomains.Clock.Curve
