import Theoretical.Bounds.LayerPrice.FiniteHeights
import Theoretical.Bounds.MetricCuts.LogSpectrum

/-! # Bounding the integral by the width of the logarithmic spectrum -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

open Unitary Module Inertia
variable {J H M R : Square d} {q s w p a b : ℝ}
variable {U : Block ℂ d n} {B : Block ℂ d k}
variable {t L : ℝ} {X Y : Square d}
open Flow Spectral

open Forms MeasureTheory
variable [Fintype V] {W : Frames ℂ d r} {D : ∀ i, Square (r i)}

theorem all_active (h : H.PosDef) (he : ∀ i, w < logList h i) :
    spectral h (Real.exp w) = 1 := by
  have hh : ∀ i, Real.exp w < h.isHermitian.eigenvalues i :=
    fun i => (Real.lt_log_iff_exp_lt (h.eigenvalues_pos i)).mp (he i)
  rw [resolve_high]
  simp only [ite_eq_left (hh _)]
  exact resolve_one _

theorem none_active (h : H.PosDef) (he : ∀ i, logList h i ≤ w) :
    spectral h (Real.exp w) = 0 := by
  have hh : ∀ i, ¬Real.exp w < h.isHermitian.eigenvalues i :=
    fun i hl => (he i).not_gt ((Real.lt_log_iff_exp_lt (h.eigenvalues_pos i)).mpr hl)
  rw [resolve_high]
  simp [resolve,hh]

theorem fee_nonneg (E : V → V → Prop) (W : Frames ℂ d r)
    (h : H.PosDef) (hD : ∀ i, (D i).PosDef) (p L : ℝ) : 0 ≤ fee E W h hD p L := by
  exact integral_nonneg fun w => (at_bounds E W h hD p w).1

theorem support_fee (h : H.PosDef) (hD : ∀ i, (D i).PosDef) (hL : 0 ≤ b)
    (hz : ∀ w, w ∉ Set.Icc (a-b) (a+b) → atLevel E W h hD p w = 0) (L : ℝ) :
    fee E W h hD p L ≤ 4*d*b := by
  let f := atLevel E W h hD p
  have hi := (price_integrable E W h hD p L).integrable_indicator measurableSet_Ioo
  have hj := (integrableOn_const (s:=Set.Icc (a-b) (a+b)) (C:=(2:ℝ)*d)
    (μ:=MeasureTheory.volume) measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have he (w : ℝ) : (Set.Ioo 0 L).indicator f w ≤
      (Set.Icc (a-b) (a+b)).indicator (fun _ => (2:ℝ)*d) w := by
    have hb : (Set.Ioo 0 L).indicator f w ≤ f w := by
      by_cases hw : w ∈ Set.Ioo 0 L
      · rw [Set.indicator_of_mem hw]
      rw [Set.indicator_of_notMem hw]
      exact (at_bounds E W h hD p w).1
    apply hb.trans
    by_cases hm : w ∈ Set.Icc (a-b) (a+b)
    · rw [Set.indicator_of_mem hm]
      exact (at_bounds E W h hD p w).2
    rw [Set.indicator_of_notMem hm]
    exact (hz w hm).le
  have hh := integral_mono hi hj he
  rw [integral_indicator measurableSet_Ioo,integral_indicator measurableSet_Icc,
    setIntegral_const,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith),
    smul_eq_mul] at hh
  exact hh.trans_eq (by ring)

end BoundaryDomains.Bounds.Budget
