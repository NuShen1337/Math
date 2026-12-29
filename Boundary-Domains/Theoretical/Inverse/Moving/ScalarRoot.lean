import Theoretical.Inverse.Profiles.CostGrowth
import Theoretical.Inverse.Moving.DriftGap

/-! # The reference spectral value in the moving comparison -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem root_below {z : ℝ} (hy : 0 ≤ y) (ha : y ≤ L.a)
    (hz : 0 < z) (hu : z ≤ y - t*L.c*L.cap y) :
    ∃ r ∈ Set.Ioc (0:ℝ) 1, r ≤ L.cap y ∧ L.gap t r = z := by
  have hg : L.gap t 0 = 0 := by simp [gap,zero_rpow L.delta_pos.ne']
  have hc : Continuous (L.gap t) := by
    have hd := L.delta_pos.le
    unfold gap
    fun_prop (disch := positivity)
  have hw : z ≤ L.gap t (L.cap y) := by rw [gap,L.cap_read hy ha]; exact hu
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc (L.cap_spec hy).1 hc.continuousOn
    (show z ∈ Set.Icc (L.gap t 0) (L.gap t (L.cap y)) from ⟨hg.trans_le hz.le,hw⟩)
  have hrp : 0 < r := hr.1.lt_of_ne (fun h => hz.ne (hg.symm.trans ((congrArg
    (L.gap t) h).trans he)))
  exact ⟨r,⟨hrp,hr.2.trans (L.cap_spec hy).2⟩,hr.2,he⟩

theorem quotient_eq (ht : t ≤ 1) (hr : r ∈ Set.Icc (0:ℝ) 1) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    L.quotient t r w * (L.gap t w-L.gap t r) = w-r := by
  by_cases hn : w = r
  · simp [hn]
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr fun h => hn ((L.gap_strict ht).injOn hw hr h))

theorem bend_eq (ht : t ≤ 1) (hr : r ∈ Set.Icc (0:ℝ) 1) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    w-r = (L.drift t r)⁻¹*(L.gap t w-L.gap t r) +
      (L.gap t w-L.gap t r)*L.bend t r w*(L.gap t w-L.gap t r) := by
  by_cases hn : w = r
  · simp [hn]
  have hh := sub_ne_zero.mpr (fun h => hn ((L.gap_strict ht).injOn hw hr h))
  rw [bend]
  field_simp
  ring

end BoundaryDomains.Clock.Curve
