import Theoretical.Inverse.Profiles.ArcBounds

/-! # Reciprocal secants of the fractional power -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem ratio_one : L.ratio 1 = L.γ := by simp [ratio]

theorem pow_lt (hs : s ∈ Set.Ico (0:ℝ) 1) : s^L.δ < 1 :=
  Real.rpow_lt_one hs.1 hs.2 L.delta_pos

theorem ratio_bounds (hs : s ∈ Set.Icc (0:ℝ) 1) :
    1 ≤ L.ratio s ∧ L.ratio s ≤ L.γ := by
  rcases hs.2.eq_or_lt with h|h
  · rw [h,ratio_one]
    exact ⟨L.gamma_gt.le,le_rfl⟩
  rw [ratio,ite_eq_right h.ne]
  have hd := sub_pos.mpr (L.pow_lt ⟨hs.1,h⟩)
  have hu := L.power_grow hs.1 hs.2 le_rfl
  rw [Real.one_rpow] at hu
  have ht := Real.rpow_le_rpow_of_exponent_ge' hs.1 hs.2 L.delta_pos.le L.delta_lt.le
  rw [Real.rpow_one] at ht
  refine ⟨(le_div_iff₀ hd).mpr (by linarith),(div_le_iff₀ hd).mpr ?_⟩
  have hv := mul_le_mul_of_nonneg_left hu L.gamma_pos.le
  rwa [← mul_assoc,gamma_delta,one_mul] at hv

theorem ratio_pos (hs : s ∈ Set.Icc (0:ℝ) 1) : 0 < L.ratio s :=
  zero_lt_one.trans_le (L.ratio_bounds hs).1

theorem ratio_inverse (hs : s ∈ Set.Ico (0:ℝ) 1) :
    (L.ratio s)⁻¹ = slope (fun x : ℝ => x^L.δ) 1 s := by
  rw [ratio,ite_eq_right hs.2.ne,inv_div,slope_def_field,Real.one_rpow]
  exact (neg_div_neg_eq _ _).symm.trans (by rw [neg_sub,neg_sub])

theorem ratio_mono : MonotoneOn L.ratio (Set.Icc 0 1) := by
  intro x hx y hy h
  rcases hy.2.eq_or_lt with he|hl
  · rw [he,ratio_one]
    exact (L.ratio_bounds hx).2
  apply (inv_le_inv₀ (L.ratio_pos hy) (L.ratio_pos hx)).mp
  rw [L.ratio_inverse ⟨hx.1,h.trans_lt hl⟩,L.ratio_inverse ⟨hy.1,hl⟩]
  exact (Real.concaveOn_rpow L.delta_pos.le L.delta_lt.le).slope_anti (show (1:ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr zero_le_one)
    ⟨hx.1,(h.trans_lt hl).ne⟩ ⟨hy.1,hl.ne⟩ h

end BoundaryDomains.Clock.Curve
