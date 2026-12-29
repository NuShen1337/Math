import Theoretical.Inverse.Profiles.LineSlope

/-! # Secants below the endpoint and growth of the reciprocal slope -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem power_secant (hr : r ∈ Set.Icc (0:ℝ) 1) (hw : w ∈ Set.Icc (0:ℝ) 1)
    (hn : w ≠ r) : (L.ratio r)⁻¹ ≤ (w^L.δ-r^L.δ)/(w-r) := by
  rcases hr.2.eq_or_lt with h|h
  · subst r
    have he := L.power_grow hw.1 hw.2 le_rfl
    rw [Real.one_rpow] at he
    rw [ratio_one,Real.one_rpow,le_div_iff_of_neg (sub_neg.mpr (hw.2.lt_of_ne hn))]
    change _ ≤ L.δ * _
    linarith
  rw [L.ratio_inverse ⟨hr.1,h⟩,slope_comm]
  have hc := Real.concaveOn_rpow L.delta_pos.le L.delta_lt.le
  have hh := hc.slope_anti hr.1 (show w ∈ Set.Ici 0 \ {r} from ⟨hw.1,hn⟩)
    (show (1:ℝ) ∈ Set.Ici 0 \ {r} from ⟨Set.mem_Ici.mpr zero_le_one,h.ne'⟩) hw.2
  rwa [slope_def_field (a:=r) (b:=w)] at hh

theorem inverted_slope (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    slope (fun x : ℝ => x^L.δ) 1 s⁻¹ = s / (s^L.δ*L.ratio s) := by
  rw [slope_def_field,ratio,ite_eq_right hs.2.ne,Real.one_rpow,Real.inv_rpow hs.1.le]
  have he := Real.rpow_pos_of_pos hs.1 L.δ
  have hn : 0 < 1-s := sub_pos.mpr hs.2
  have hh : 0 < 1-s^L.δ := sub_pos.mpr (L.pow_lt ⟨hs.1.le,hs.2⟩)
  have hv : 0 < s := hs.1
  field_simp

end BoundaryDomains.Clock.Curve
