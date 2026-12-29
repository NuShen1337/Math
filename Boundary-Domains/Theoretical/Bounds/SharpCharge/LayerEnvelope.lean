import Theoretical.Bounds.SharpCharge.WindowArea
import Theoretical.Bounds.SharpCharge.LayerRange
import Theoretical.Bounds.Observation.IntervalLog
import Theoretical.Bounds.Observation.TrialData

/-! # Comparing charge against the two clipped spectral counts -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Factor Module Inertia Flow
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} [Fintype V] {r : V → ℕ} {E : V → V → Prop}
variable {d n : ℕ} {p w a b L : ℝ} {U : Block ℂ d n} {W : Frames ℂ d r}
variable {H : Square d}

open MeasureTheory

theorem crossing_bounds (hL : ∀ i, ¬ E i i) (hS : ∀ i j, E i j → E j i)
    (hw : Ortho W) (h : H.PosDef) (hp : 0 < p) (a : ℝ) (hw' : 0 < w) :
    atLevel E W h (fun i => positive_metric_block h (hw i)) p w ≤
      Level.crossing (logList h) a (Fintype.card V) w := by
  have hx := (height_bounds hL hS hw h hp w).2
  rcases lt_or_ge w a with ha|ha
  · rw [Level.crossing_low _ _ hw' ha,count_height h hw']
    exact hx.trans (min_le_left ..)
  · rw [Level.crossing_high _ _ hw' ha,count_height h hw']
    exact hx.trans (min_le_right ..)

theorem fee_mean (hL : ∀ i, ¬ E i i) (hS : ∀ i j, E i j → E j i)
    (hw : Ortho W) (h : H.PosDef) (h₀ : 1 ≤ H) (hp : 0 < p) (ha : 0 ≤ a)
    (hs : Flow.volume H = d*a) (L : ℝ) :
    fee E W h (fun i => positive_metric_block h (hw i)) p L ≤
      ((Fintype.card V:ℝ)+1)/2 * ∑ i, |logList h i-a| := by
  let f := atLevel E W h (fun i => positive_metric_block h (hw i)) p
  have hi := (price_integrable E W h (fun i => positive_metric_block h (hw i)) p L)
    |>.integrable_indicator measurableSet_Ioo
  have hb (w : ℝ) : (Set.Ioo (0:ℝ) L).indicator f w ≤
      Level.crossing (logList h) a (Fintype.card V) w := by
    by_cases hm : w ∈ Set.Ioo (0:ℝ) L
    · rw [Set.indicator_of_mem hm]
      exact crossing_bounds hL hS hw h hp a hm.1
    rw [Set.indicator_of_notMem hm]
    exact Level.crossing_nonnegative _ _ _ (Nat.cast_nonneg _)
  have hh := integral_mono hi (Level.crossing_integrable _ _ _) hb
  rw [integral_indicator measurableSet_Ioo,
    Level.crossing_integral (list_nonneg h h₀) ha ((list_volume h).trans hs)] at hh
  exact hh

end BoundaryDomains.Bounds.Budget
