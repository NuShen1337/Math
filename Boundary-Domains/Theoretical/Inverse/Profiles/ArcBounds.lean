import Theoretical.Inverse.Profiles.CurveBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # The inverse of the increasing arc -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem arc_zero : L.arc 0 = 0 := by simp [arc,zero_rpow L.delta_pos.ne']

theorem arc_one : L.arc 1 = 1 := by simp [arc,a]

theorem arc_continuous : Continuous L.arc := by
  have hd := L.delta_pos.le
  unfold arc
  fun_prop (disch := positivity)

theorem power_grow (hs : 0 ≤ s) (hr : s ≤ r) (hr' : r ≤ 1) :
    L.δ * (r-s) ≤ r^L.δ-s^L.δ := by
  rcases hr.eq_or_lt with he|hu
  · simp [he]
  have hp := hs.trans_lt hu
  have ha := (Real.concaveOn_rpow L.delta_pos.le L.delta_lt.le).le_slope_of_hasDerivAt
    hs hp.le hu (Real.hasDerivAt_rpow_const (Or.inl hp.ne'))
  rw [slope_def_field] at ha
  have h1 : 1 ≤ r^(L.δ-1) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp hr' (sub_nonpos.mpr L.delta_lt.le)
  exact (le_div_iff₀ (sub_pos.mpr hu)).mp
    ((le_mul_of_one_le_right L.delta_pos.le h1).trans ha)

theorem arc_grow (hs : 0 ≤ s) (hr : s ≤ r) (hr' : r ≤ 1) :
    L.a*L.δ * (r-s) ≤ L.arc r - L.arc s := by
  have hk := mul_le_mul_of_nonneg_left (L.power_grow hs hr hr') L.a_pos.le
  have hn := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hr 2) L.b_pos.le
  unfold arc
  linarith

theorem arc_strict : StrictMonoOn L.arc (Set.Icc 0 1) := by
  intro s hs r hr h
  exact sub_pos.mp ((mul_pos (mul_pos L.a_pos L.delta_pos) (sub_pos.mpr h)).trans_le
    (L.arc_grow hs.1 h.le hr.2))

theorem site_spec (hy : y ∈ Set.Icc (0:ℝ) 1) :
    L.site y ∈ Set.Icc (0:ℝ) 1 ∧ L.arc (L.site y) = y := by
  apply Function.invFunOn_pos
  apply intermediate_value_Icc zero_le_one L.arc_continuous.continuousOn
  rwa [L.arc_zero,L.arc_one]

theorem site_mono : MonotoneOn L.site (Set.Icc 0 1) := by
  intro x hx y hy h
  obtain ⟨hx',he⟩ := L.site_spec hx
  obtain ⟨hy',hf⟩ := L.site_spec hy
  exact (L.arc_strict.le_iff_le hx' hy').mp (he.trans_le (h.trans hf.ge))

end BoundaryDomains.Clock.Curve
