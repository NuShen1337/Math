import Theoretical.Bounds.MetricEndpoints.MetricBand
import Paper.Bounds.LayerPrice.PointwiseCharge
import Paper.Bounds.Volume.MovingMetric

/-! # Exact finite-interval layer identities for the two moving volumes -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d m n : ℕ} {M N Z : Square d}
variable {V : Type} [Fintype V] {P : Table V d} {Q : ℝ → Table V d}
variable {X Y : ℝ → Square d} {t T : ℝ}

open MeasureTheory Forms

theorem shifted_integral (h : M.PosDef) {L a : ℝ} (ha : 0 ≤ a)
    (hb : ∀ i, logList h i ≤ L) :
    (∫ w in Set.Ioo (0:ℝ) L, (height h (w+a):ℝ)) =
      ∑ i, max (logList h i-a) 0 := by
  let f := fun i => logList h i-a
  have he : (Set.Ioo (0:ℝ) L).indicator (fun w => (height h (w+a):ℝ)) =
      Level.count f := by
    ext w
    by_cases hw : w ∈ Set.Ioo (0:ℝ) L
    · rw [Set.indicator_of_mem hw]
      exact (shifted_height h hw.1 a).symm
    rw [Set.indicator_of_notMem hw]
    symm
    by_cases hp : 0 < w
    · have hm := le_of_not_gt fun hlt => hw ⟨hp,hlt⟩
      rw [Level.count_pos f hp]
      have hx (i : Fin d) : ¬ w < f i := (le_trans
        (sub_le_self _ ha) ((hb i).trans hm)).not_gt
      simp [hx]
    exact Level.count_le_zero _ (not_lt.mp hp)
  rw [← integral_indicator measurableSet_Ioo,he]
  exact Level.count_integral f

theorem metric_layer (hq : IsPath P Q) (hp : ∀ t ≥ 0, ∀ i, IsProjection (Q t i))
    (hr : ∀ t ≥ 0, ∀ i, (Q t i).rank = (P i).rank)
    (hy : Transport Q X Y) (ht : 0 ≤ T) :
    (∫ w in Set.Ioo (0:ℝ) (Fintype.card V*T),
      (height (metric_pos (hy.reciprocal T ht)) w:ℝ)) = (totalRank P:ℝ)*T := by
  let h := metric_pos (hy.reciprocal T ht)
  have he := shifted_integral h (le_refl (0:ℝ)) (log_ceiling hy hp ht)
  have hs (i : Fin d) := list_nonneg h (above_identity hq hp hy ht) i
  simpa only [add_zero,sub_zero,max_eq_left (hs _),list_volume,
    ambient_volume hy ht hp hr] using he

theorem log_ceiling_of_band (h : M.PosDef) {L : ℝ}
    (hm : M ≤ Real.exp L • (1:Square d)) (i : Fin d) : logList h i ≤ L := by
  rw [resolve_original h,← resolve_one h.isHermitian.eigenvectorUnitary,
    resolve_scale,resolved_le] at hm
  exact (Real.log_le_iff_le_exp (h.eigenvalues_pos i)).mpr (by simpa using hm i)

theorem column_layer (hq : IsPath P Q) (hp : ∀ t ≥ 0, ∀ i, IsProjection (Q t i))
    (hy : Transport Q X Y) (ht : 0 ≤ T) {B : Block ℂ d n} (hb : Bᴴ*B = 1)
    {a : ℝ} (ha : 0 ≤ a) :
    let h := positive_metric_block (metric_pos (hy.reciprocal T ht)) hb
    (∫ w in Set.Ioo (0:ℝ) (Fintype.card V*T), (height h (w+a):ℝ)) =
      ∑ i, max (logList h i-a) 0 := by
  exact shifted_integral _ ha (log_ceiling_of_band _
    (((exponential_band hq hp hy ht).2 _ _ hb).2))

end BoundaryDomains.Bounds.Flow
