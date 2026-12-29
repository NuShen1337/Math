import Statement.Bounds.SharpCharge.HeightEnvelope
import Theoretical.Bounds.LayerIntegral.LayerSum

/-! # The exact sum of centered distances over a finite spectrum -/

noncomputable section
namespace BoundaryDomains.Bounds.Level

open Finset MeasureTheory

variable {d : ℕ} {a n w : ℝ} {f : Fin d → ℝ}

theorem crossing_low (f : Fin d → ℝ) (n : ℝ) (hw : 0 < w) (ha : w < a) :
    crossing f a n w = d-count f w := by
  have he : count (fun i => min (f i) a) w = count f w := by
    simp [count_pos _ hw,lt_min_iff,ha]
  have hc : count (fun _ : Fin d => a) w = d := by
    simp [count_pos _ hw,ha]
  simp [crossing,he,hc]

theorem crossing_high (f : Fin d → ℝ) (n : ℝ) (hw : 0 < w) (ha : a ≤ w) :
    crossing f a n w = n*count f w := by
  have he : count (fun i => min (f i) a) w = 0 := by
    simp [count_pos _ hw,lt_min_iff,ha.not_gt]
  have hc : count (fun _ : Fin d => a) w = 0 := by
    simp [count_pos _ hw,ha.not_gt]
  simp [crossing,he,hc]

theorem crossing_nonnegative (f : Fin d → ℝ) (a w : ℝ) (hn : 0 ≤ n) :
    0 ≤ crossing f a n w := by
  by_cases hw : 0 < w
  · rcases lt_or_ge w a with ha|ha
    · rw [crossing_low f n hw ha,count_pos _ hw]
      apply sub_nonneg.mpr
      exact_mod_cast (card_filter_le _ _).trans_eq (by simp)
    · rw [crossing_high f n hw ha,count_pos _ hw]
      positivity
  · simp [crossing,count_le_zero _ (not_lt.mp hw)]

theorem crossing_integrable (f : Fin d → ℝ) (a n : ℝ) : Integrable (crossing f a n) := by
  exact ((count_integrable _).sub (count_integrable _)).add
    (((count_integrable _).sub (count_integrable _)).const_mul n)

theorem centered_sum (f : Fin d → ℝ) (ha : ∑ i, f i = d*a) :
    (∑ i, |f i - a|) = 2*((d:ℝ)*a-∑ i, min (f i) a) := by
  have h (i : Fin d) : |f i - a| = f i + a - 2*min (f i) a := by
    rcases le_total (f i) a with hx|hx
    · rw [abs_of_nonpos (sub_nonpos.mpr hx),min_eq_left hx]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hx),min_eq_right hx]
      ring
  simp only [h,sum_sub_distrib,sum_add_distrib,← mul_sum,ha,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  ring

theorem crossing_integral (hf : ∀ i, 0 ≤ f i) (ha : 0 ≤ a)
    (hs : ∑ i, f i = d*a) (n : ℝ) :
    (∫ w, crossing f a n w) = (n+1)/2 * ∑ i, |f i-a| := by
  let g := fun _ : Fin d => a
  let m := fun i => min (f i) a
  have hg : ∀ i, 0 ≤ g i := fun _ => ha
  have hm : ∀ i, 0 ≤ m i := fun i => le_min (hf i) ha
  have he : ∑ i, g i = d*a := by simp [g]
  change (∫ w, count g w - count m w + n*(count f w-count m w)) = _
  rw [integral_add ((count_integrable g).sub' (count_integrable m))
    (((count_integrable f).sub' (count_integrable m)).const_mul n),
    integral_sub (count_integrable g) (count_integrable m),integral_const_mul,
    integral_sub (count_integrable f) (count_integrable m),
    layer_value g hg,layer_value m hm,layer_value f hf,he,hs,centered_sum f hs]
  dsimp only [m]
  ring

end BoundaryDomains.Bounds.Level
