import Statement.Inverse.Profiles.ComparisonData
import Theoretical.Inverse.Profiles.ArcBounds

/-! # Concavity of the upper spectral arc -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem arc_deriv (hs : 0 < s) : HasDerivAt L.arc (L.speed s) s := by
  have h := ((Real.hasDerivAt_rpow_const (p := L.δ) (Or.inl hs.ne')).const_mul L.a).add
    (((hasDerivAt_id' s).pow 2).const_mul L.b)
  convert h using 1
  · rfl
  simp only [speed]
  norm_num
  ring

theorem speed_deriv (hs : 0 < s) :
    HasDerivAt L.speed (L.a*L.δ*(L.δ-1)*s^(L.δ-1-1)+2*L.b) s := by
  have h := ((Real.hasDerivAt_rpow_const (p := L.δ-1) (Or.inl hs.ne')).const_mul
    (L.a*L.δ)).add ((hasDerivAt_id' s).const_mul (2*L.b))
  convert h using 1
  · rfl
  ring

theorem speed_anti : AntitoneOn L.speed (Set.Ioc 0 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
    (fun x hx => (L.speed_deriv hx.1).continuousAt.continuousWithinAt) ?_ ?_
  · intro x hx
    exact (L.speed_deriv (interior_subset hx).1).differentiableAt.differentiableWithinAt
  intro x hx
  obtain ⟨hl,hu⟩ := interior_subset hx
  rw [(L.speed_deriv hl).deriv]
  have h₁ : 1 ≤ x^(L.δ-1-1) := one_le_rpow_of_pos_of_le_one_of_nonpos hl hu
    (by linarith [L.delta_lt])
  have hm := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ L.a*L.δ*(1-L.δ) from
    mul_nonneg (mul_nonneg L.a_pos.le L.delta_pos.le) (sub_nonneg.mpr L.delta_lt.le))
  linarith [L.curvature]

theorem arc_concave : ConcaveOn ℝ (Set.Icc 0 1) L.arc := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _) L.arc_continuous.continuousOn ?_ ?_
  · rw [interior_Icc]
    exact fun _ hx => (L.arc_deriv hx.1).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro x hx y hy he
  rw [(L.arc_deriv hx.1).deriv,(L.arc_deriv hy.1).deriv]
  exact L.speed_anti ⟨hx.1,hx.2.le⟩ ⟨hy.1,hy.2.le⟩ he

end BoundaryDomains.Clock.Curve
