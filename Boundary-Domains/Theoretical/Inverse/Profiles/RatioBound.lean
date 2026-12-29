import Theoretical.Inverse.Profiles.ChordSlope

/-! # A growth estimate that also covers the continuous endpoint -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem ratio_weighted (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (h : x ≤ y) : x*L.ratio y ≤ y*L.ratio x := by
  rcases h.eq_or_lt with e|h'
  · exact e ▸ le_rfl
  rcases hx.1.eq_or_lt with e|hx'
  · rw [← e,zero_mul]
    exact mul_nonneg hy.1 (L.ratio_pos ⟨le_rfl,zero_le_one⟩).le
  have hc := Real.concaveOn_rpow L.delta_pos.le L.delta_lt.le
  have hh : (1:ℝ) ∈ Set.Ici 0 := Set.mem_Ici.mpr zero_le_one
  have hs : 1 < x⁻¹ := one_lt_inv₀ hx' |>.mpr (h'.trans_le hy.2)
  have hu := (L.ratio_pos hx)
  have hv := (L.ratio_pos hy)
  have hp := Real.rpow_pos_of_pos hx' L.δ
  rcases hy.2.eq_or_lt with he|hy'
  · have hd := hc.slope_le_of_hasDerivAt hh (Set.mem_Ici.mpr (zero_lt_one.trans hs).le)
      hs (Real.hasDerivAt_rpow_const (Or.inl one_ne_zero))
    rw [L.inverted_slope ⟨hx',h'.trans_le hy.2⟩,Real.one_rpow,mul_one,
      div_le_iff₀ (mul_pos hp hu)] at hd
    have ht := mul_le_mul_of_nonneg_right hd L.gamma_pos.le
    rw [he,L.ratio_one,one_mul]
    refine ht.trans ?_
    rw [mul_comm _ L.γ,← mul_assoc,L.gamma_delta,one_mul]
    exact mul_le_of_le_one_left hu.le (Real.rpow_le_one hx.1 hx.2 L.delta_pos.le)
  have hy'' := hx'.trans h'
  have h₁ := (one_lt_inv₀ hy'').mpr hy'
  have hn := hc.slope_anti hh
    (show y⁻¹ ∈ Set.Ici 0 \ {1} from ⟨(zero_lt_one.trans h₁).le,h₁.ne'⟩)
    (show x⁻¹ ∈ Set.Ici 0 \ {1} from ⟨(zero_lt_one.trans hs).le,hs.ne'⟩)
    ((inv_le_inv₀ hy'' hx').mpr h)
  rw [L.inverted_slope ⟨hx',h'.trans_le hy.2⟩,L.inverted_slope ⟨hy'',hy'⟩,
    div_le_div_iff₀ (mul_pos hp hu) (mul_pos (Real.rpow_pos_of_pos hy'' L.δ) hv)] at hn
  apply le_of_mul_le_mul_left _ hp
  have ht := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx.1 h L.delta_pos.le)
    (mul_nonneg hx.1 hv.le)
  linarith

end BoundaryDomains.Clock.Curve
