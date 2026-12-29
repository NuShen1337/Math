import Theoretical.Inverse.PowerLaw.StepLinear

/-! # Uniform comparison on all levels at which the ramp is active -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem depth_positive (k : ℕ) : 0 < L.depthCost k :=
  Real.rpow_pos_of_pos (by positivity) _

theorem change_positive : 0 < L.changeBound := by
  have h₁ := L.c_pos
  have h₂ := L.a_pos
  have h₃ := L.ceiling_pos
  have h₄ := L.gamma_pos
  unfold changeBound
  positivity

theorem shift_positive : 0 < L.shiftBound := by
  have h₁ := L.c_pos
  have h₂ := L.ceiling_pos
  have h₃ := L.change_positive
  unfold shiftBound
  positivity

theorem depth_eq (j : ℕ) : L.depthCost j = L.costScale j/(1+j) := by
  rw [depthCost,costScale,neg_add,Real.rpow_add (by positivity : (0:ℝ) < 1+j),
    Real.rpow_neg_one,div_eq_mul_inv]

theorem power_shift {k j : ℕ} (h : 1+(k:ℝ) ≤ 4*(1+j)) {u : ℝ} (hu : 0 ≤ u) :
    (1+(j:ℝ))^(-u) ≤ 4^u * (1+(k:ℝ))^(-u) := by
  have hh := Real.rpow_le_rpow_of_nonpos (by positivity) h (neg_nonpos.mpr hu)
  rw [Real.mul_rpow (by norm_num) (by positivity),Real.rpow_neg (by norm_num : (0:ℝ)≤4)] at hh
  exact (inv_mul_le_iff₀ (by positivity : (0:ℝ) < 4^u)).mp hh

theorem active_rates {k j : ℕ} (h : k < 2*(j+1)) :
    L.costScale j ≤ 4^(L.m+1)*L.costScale k ∧
    L.depthCost j ≤ 4^(L.m+1)*L.depthCost k := by
  have he : 1+(k:ℝ) ≤ 4*(1+j) := by
    exact_mod_cast (show 1+k ≤ 4*(1+j) by omega)
  have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
    (le_add_of_nonneg_right zero_le_one : L.m ≤ L.m+1)
  exact ⟨(power_shift he L.m_positive.le).trans
    (mul_le_mul_of_nonneg_right hh (L.cost_pos k).le),
    power_shift he (add_nonneg L.m_positive.le zero_le_one)⟩

end BoundaryDomains.Clock.Curve
