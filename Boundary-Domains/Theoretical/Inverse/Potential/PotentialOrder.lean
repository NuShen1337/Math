import Statement.Inverse.Advance.AdvanceData
import Theoretical.Inverse.Profiles.ArcBounds

/-! # A bounded primitive of the truncated inverse-square slope -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem tip : 1/(1-(1-L.δ)) = L.γ := by simp [δ]

theorem potential_line (hx : 1-L.δ ≤ x) :
    L.potential x = L.γ+L.γ^2*(x-(1-L.δ)) := by
  rw [potential]
  split
  · rename_i h
    rw [le_antisymm h hx,sub_self,mul_zero,add_zero,L.tip]
  · rfl

theorem potential_interval (hx : x ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ L.potential x ∧ L.potential x ≤ 2*L.γ := by
  have hd := L.delta_pos
  have hg := L.gamma_pos
  rcases le_total x (1-L.δ) with h|h
  · rw [potential,ite_eq_left h]
    have hp : 0 < 1-x := by linarith
    have hu := one_div_le_one_div_of_le hd (by linarith : L.δ ≤ 1-x)
    rw [δ,one_div (L.γ⁻¹),inv_inv] at hu
    exact ⟨by positivity,by linarith⟩
  rw [L.potential_line h]
  have he : L.γ^2*L.δ = L.γ := by rw [sq,mul_assoc,gamma_delta,mul_one]
  constructor
  · exact add_nonneg hg.le (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h))
  · linarith [mul_le_mul_of_nonneg_left hx.2 (sq_nonneg L.γ)]

theorem inverse_square_step (h : x ≤ y) (hy : y < 1) {z : ℝ}
    (hz : 0 ≤ z) (h₁ : z*(1-x) ≤ 1) :
    (y-x)*z^2 ≤ 1/(1-y) - 1/(1-x) := by
  have hu := sub_pos.mpr hy
  have hv := sub_pos.mpr (h.trans_lt hy)
  have ha : z*(1-y) ≤ 1 := (mul_le_mul_of_nonneg_left
    (sub_le_sub_left h 1) hz).trans h₁
  have hk := mul_le_mul ha h₁ (mul_nonneg hz hv.le) zero_le_one
  have hh := mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr h)
  field_simp
  linarith only [hh]

end BoundaryDomains.Clock.Curve
