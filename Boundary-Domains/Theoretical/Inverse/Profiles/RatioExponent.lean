import Theoretical.Inverse.Profiles.RatioBound

/-! # The full power of the ratio at a positive left endpoint -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Finset Filter Topology
open scoped Classical ComplexOrder

open Real

variable (L : Curve) {x y : ℝ}

theorem ratio_growth (hx : 0 < x) (h : x ≤ y) (hy : y ≤ 1) :
    L.ratio y ≤ (y/x)^(1-L.δ) * L.ratio x := by
  have hpos := hx.trans_le h
  have hu := L.ratio_pos ⟨hx.le,h.trans hy⟩
  have hv := L.ratio_pos ⟨hpos.le,hy⟩
  have hp := Real.rpow_pos_of_pos hx L.δ
  have hq := Real.rpow_pos_of_pos hpos L.δ
  rw [Real.div_rpow hpos.le hx.le,Real.rpow_sub hpos,Real.rpow_sub hx,
    Real.rpow_one,Real.rpow_one,div_div_div_eq,div_mul_eq_mul_div,
    le_div_iff₀ (mul_pos hq hx)]
  rcases h.eq_or_lt with e|h'
  · subst y
    exact le_of_eq (by ring)
  have hc := Real.concaveOn_rpow L.delta_pos.le L.delta_lt.le
  have hh : (1:ℝ) ∈ Set.Ici 0 := Set.mem_Ici.mpr zero_le_one
  have hs : 1 < x⁻¹ := (one_lt_inv₀ hx).mpr (h'.trans_le hy)
  rcases hy.eq_or_lt with he|hy'
  · have hd := hc.slope_le_of_hasDerivAt hh (Set.mem_Ici.mpr (zero_lt_one.trans hs).le)
      hs (Real.hasDerivAt_rpow_const (Or.inl one_ne_zero))
    rw [L.inverted_slope ⟨hx,h'.trans_le hy⟩,Real.one_rpow,mul_one,
      div_le_iff₀ (mul_pos hp hu)] at hd
    have ht := mul_le_mul_of_nonneg_left hd L.gamma_pos.le
    rw [← mul_assoc L.γ,L.gamma_delta,one_mul] at ht
    rw [he,L.ratio_one,Real.one_rpow,one_mul,one_mul]
    exact ht
  have h₁ := (one_lt_inv₀ hpos).mpr hy'
  have hn := hc.slope_anti hh
    (show y⁻¹ ∈ Set.Ici 0 \ {1} from ⟨(zero_lt_one.trans h₁).le,h₁.ne'⟩)
    (show x⁻¹ ∈ Set.Ici 0 \ {1} from ⟨(zero_lt_one.trans hs).le,hs.ne'⟩)
    ((inv_le_inv₀ hpos hx).mpr h)
  rw [L.inverted_slope ⟨hx,h'.trans_le hy⟩,L.inverted_slope ⟨hpos,hy'⟩,
    div_le_div_iff₀ (mul_pos hp hu) (mul_pos hq hv)] at hn
  linarith

end BoundaryDomains.Clock.Curve
