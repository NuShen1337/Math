import Statement.Inverse.Advance.AdvanceData
import Theoretical.Inverse.Profiles.ArcTangent

/-! # The natural power scale of the discrepancy -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem factor_power (hs : 0 < s) :
    L.gapFactor s = s^(1-L.δ)*s := by
  rw [gapFactor,show 2-L.δ = (1-L.δ)+1 by ring,Real.rpow_add_one hs.ne']

theorem factor_mono (hs : 0 ≤ s) (hr : s ≤ r) : L.gapFactor s ≤ L.gapFactor r :=
  Real.rpow_le_rpow hs hr (by linarith [L.delta_lt] : 0 ≤ 2-L.δ)

theorem factor_bounds (hs : s ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ L.gapFactor s ∧ L.gapFactor s ≤ 1 :=
  ⟨Real.rpow_nonneg hs.1 _, Real.rpow_le_one hs.1 hs.2 (by linarith [L.delta_lt])⟩

theorem factor_cancel (hs : 0 < s) : s^L.δ * L.gapFactor s = s^2 := by
  rw [gapFactor,← Real.rpow_add hs,add_sub_cancel,Real.rpow_two]

theorem power_step_tangent (hs : 0 < s) (hr : 0 ≤ r) :
    s-r ≤ L.γ*s^(1-L.δ)*(s^L.δ-r^L.δ) := by
  have hh := concave_tangent (Real.concaveOn_rpow L.delta_pos.le L.delta_lt.le)
    hr hs.le (Real.hasDerivAt_rpow_const (Or.inl hs.ne'))
  have hp := mul_pos L.gamma_pos (Real.rpow_pos_of_pos hs (1-L.δ))
  have he : L.γ*s^(1-L.δ)*(L.δ*s^(L.δ-1)) = 1 := by
    rw [mul_mul_mul_comm,← Real.rpow_add hs,L.gamma_delta]
    simp
  conv_lhs => rw [← one_mul (s-r),← he,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) hp.le

theorem power_lower_tangent (hs : 0 < s) (hr : 0 ≤ r) :
    L.γ*s^(1-L.δ)*(r^L.δ-s^L.δ) ≤ r-s := by
  linarith only [L.power_step_tangent hs hr]

end BoundaryDomains.Clock.Curve
