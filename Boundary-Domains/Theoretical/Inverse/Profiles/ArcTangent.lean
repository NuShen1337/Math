import Theoretical.Inverse.Profiles.ArcConcavity

/-! # A supporting line with slope strictly larger than the clock decrement -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem concave_tangent {S : Set ℝ} {f : ℝ → ℝ} {k : ℝ} (hf : ConcaveOn ℝ S f)
    (hs : s ∈ S) (hr : r ∈ S) (hd : HasDerivAt f k r) :
    f s ≤ f r + k*(s-r) := by
  rcases lt_trichotomy s r with h|h|h
  · have hh := hf.le_slope_of_hasDerivAt hs hr h hd
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h)] at hh
    linarith
  · simp [h]
  · have hh := hf.slope_le_of_hasDerivAt hr hs h hd
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr h)] at hh
    linarith

theorem arc_tangent (hs : s ∈ Set.Icc (0:ℝ) 1) (hr : r ∈ Set.Ioc (0:ℝ) 1) :
    L.arc s ≤ L.arc r + L.speed r * (s-r) :=
  concave_tangent L.arc_concave hs (Set.Ioc_subset_Icc_self hr) (L.arc_deriv hr.1)

theorem speed_gt (hr : r ∈ Set.Ioc (0:ℝ) 1) :
    L.c < L.speed r := by
  have he := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr.1 hr.2
    (sub_nonpos.mpr L.delta_lt.le)
  exact L.slope_pos.trans_le ((le_mul_of_one_le_right
    (mul_nonneg L.a_pos.le L.delta_pos.le) he).trans
      (le_add_of_nonneg_right (mul_nonneg L.c_pos.le hr.1.le)))

end BoundaryDomains.Clock.Curve
