import Theoretical.Bounds.LayerIntegral.LayerSum

/-! # Integrating the pointwise cap for the retained and ambient dimensions -/

noncomputable section
namespace BoundaryDomains.Bounds.Level

open Finset MeasureTheory Set
open scoped Classical

variable {I V : Type} {L c : ℝ} {r : V → ℕ} {d : ℕ}

variable [Fintype V]

theorem integrated (f : Fin d → ℝ) (g : ∀ v, Fin (r v) → ℝ)
    (hf : ∀ i, 0 ≤ f i)
    (h : ∀ w > 0, (∑ v, count (fun j => g v j - L) w) ≤ c * count f w) :
    (∑ v, ∑ j, g v j) ≤ c * (∑ i, f i) + (∑ v, (r v:ℝ))*L := by
  let F := fun v => count (fun j => g v j - L)
  have hi (v) : Integrable (F v) := count_integrable _
  have hc (w : ℝ) : (∑ v, F v w) ≤ c * count f w := by
    rcases le_or_gt w 0 with hw|hw
    · simp [F,count_le_zero _ hw]
    exact h w hw
  have he := integral_mono (integrable_finsetSum Finset.univ (fun v _ => hi v))
    ((count_integrable f).const_mul c) hc
  rw [integral_finsetSum _ (fun v _ => hi v), integral_const_mul,layer_value f hf] at he
  have hl := Finset.sum_le_sum (s := Finset.univ) fun v _ => layer_lower (g v) L
  simp only [Fintype.card_fin,Finset.sum_sub_distrib,← Finset.sum_mul] at hl
  exact sub_le_iff_le_add.mp (hl.trans he)

end BoundaryDomains.Bounds.Level
