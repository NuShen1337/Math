import Theoretical.Bounds.LayerIntegral.StepIntegral

/-! # Layer integration for a finite list of real numbers -/

noncomputable section
namespace BoundaryDomains.Bounds.Level

open Finset MeasureTheory Set
open scoped Classical

variable {I V : Type} {L c : ℝ} {r : V → ℕ} {d : ℕ}

variable [Fintype I]

theorem count_integrable (f : I → ℝ) : Integrable (count f) :=
  integrable_finsetSum _ fun i _ => step_integrable (f i)

theorem count_integral (f : I → ℝ) :
    (∫ w, count f w) = ∑ i, max (f i) 0 := by
  unfold count
  rw [integral_finsetSum _ (fun i _ => step_integrable (f i))]
  exact sum_congr rfl fun i _ => step_integral (f i)

theorem layer_lower (f : I → ℝ) (L : ℝ) :
    ∑ i, f i - (Fintype.card I:ℝ)*L ≤ ∫ w, count (fun i => f i - L) w := by
  rw [count_integral]
  have hl := sum_le_sum (s := Finset.univ) (fun i _ => le_max_left (f i-L) 0)
  simpa only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] using hl

theorem layer_value (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∫ w, count f w) = ∑ i, f i := by
  rw [count_integral]
  exact sum_congr rfl fun i _ => max_eq_left (hf i)

end BoundaryDomains.Bounds.Level
