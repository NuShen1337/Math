import Statement.Bounds.LayerIntegral.LevelData

/-! # An indicator integrates to the positive part of its height -/

noncomputable section
namespace BoundaryDomains.Bounds.Level

open Finset MeasureTheory Set
open scoped Classical

variable {I V : Type} {L c : ℝ} {r : V → ℕ} {d : ℕ}

theorem step_integrable (a : ℝ) : Integrable (step a) := by
  apply (integrable_indicator_iff measurableSet_Ioo).mpr
  exact integrableOn_const (s := Ioo 0 a) (C := (1:ℝ)) (μ := volume) measure_Ioo_lt_top.ne

theorem step_integral (a : ℝ) : (∫ w, step a w) = max a 0 := by
  unfold step
  rw [integral_indicator measurableSet_Ioo,setIntegral_const,Measure.real,
    Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal',smul_eq_mul,mul_one]

theorem count_le_zero [Fintype I] (f : I → ℝ) {w : ℝ} (hw : w ≤ 0) :
    count f w = 0 := by
  exact sum_eq_zero fun i _ => Set.indicator_of_notMem
    (show w ∉ Ioo 0 (f i) from fun h => hw.not_gt h.1) _

theorem count_pos [Fintype I] (f : I → ℝ) {w : ℝ} (hw : 0 < w) :
    count f w = ((Finset.univ.filter fun i => w < f i).card : ℝ) := by
  simp [count,step,Set.indicator,hw]

end BoundaryDomains.Bounds.Level
