import Theoretical.Bounds.LayerIntegral.LayerSum

/-! # Integration with a height-dependent increment and an additive error -/

noncomputable section
namespace BoundaryDomains.Bounds.Level

open Finset MeasureTheory Set
open scoped Classical

variable {I V : Type} {L c : ℝ} {r : V → ℕ} {d : ℕ}

variable [Fintype V] {p e : ℝ} {z : ℝ → ℝ}

theorem integrated_price (f : Fin d → ℝ) (g : ∀ v, Fin (r v) → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hL : 0 ≤ L) (hz : IntegrableOn z (Ioo 0 L))
    (hin : ∀ w ∈ Ioo 0 L, (∑ v, count (fun j => g v j - p) w) ≤ c*(count f w+z w)+e)
    (hout : ∀ w, 0 < w → L ≤ w → (∑ v, count (fun j => g v j - p) w) ≤ c*count f w) :
    (∑ v, ∑ j, g v j) ≤ c*((∑ i, f i)+(∫ w in Ioo 0 L, z w)) + L*e +
      (∑ v, (r v:ℝ))*p := by
  let F := fun v => count (fun j => g v j - p)
  have hi (v) : Integrable (F v) := count_integrable _
  let Z := (Ioo 0 L).indicator z
  have hZ : Integrable Z := hz.integrable_indicator measurableSet_Ioo
  have hC (w : ℝ) : (∑ v, F v w) ≤ c*(count f w+Z w)+step L w*e := by
    by_cases hw : w ∈ Ioo 0 L
    · simpa only [Z,step,Set.indicator_of_mem hw,one_mul] using hin w hw
    unfold Z step
    rw [Set.indicator_of_notMem hw,Set.indicator_of_notMem hw,add_zero,zero_mul,add_zero]
    rcases le_or_gt w 0 with h0|h0
    · simp [F,count_le_zero _ h0]
    exact hout w h0 (le_of_not_gt fun h => hw ⟨h0,h⟩)
  have h := integral_mono (integrable_finsetSum univ (fun v _ => hi v))
    ((((count_integrable f).add hZ).const_mul c).add ((step_integrable L).mul_const e)) hC
  simp only [Pi.add_apply] at h
  rw [integral_finsetSum _ (fun v _ => hi v),integral_add (f:=fun w => c*(count f w+Z w))
    (((count_integrable f).add hZ).const_mul c) ((step_integrable L).mul_const e),
    integral_const_mul,integral_add (count_integrable f) hZ,layer_value f hf,
    integral_mul_const,step_integral,max_eq_left hL] at h
  unfold Z at h
  rw [integral_indicator measurableSet_Ioo] at h
  have hl := Finset.sum_le_sum (s:=univ) fun v _ => layer_lower (g v) p
  simp only [Fintype.card_fin,Finset.sum_sub_distrib,← Finset.sum_mul] at hl
  exact sub_le_iff_le_add.mp (hl.trans h)

end BoundaryDomains.Bounds.Level
