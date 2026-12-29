import Theoretical.Bounds.BasisChange.IntervalMasks
import Theoretical.Bounds.BasisChange.CellIntegral

/-! # The charge integral as a finite sum at the actual retained heights -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Module Inertia
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {V : Type} {r : V → ℕ} {E : V → V → Prop}
variable {d n m : ℕ} {p : ℝ} {U : Block ℂ d n} {W : Frames ℂ d r}
variable {R : Square n} {D : ∀ i, Square (r i)}

open MeasureTheory
variable [Fintype V] {H : Square d} {L : ℝ}

theorem price_sum (E : V → V → Prop) (W : Frames ℂ d r) (h : H.PosDef)
    (hD : ∀ i, (D i).PosDef) (p : ℝ) (hL : 0 < L) :
    ∃ P : Finset (ℝ × ℝ),
      (∀ u ∈ P, 0 ≤ u.1 ∧ u.1 < u.2 ∧ u.2 ≤ L ∧
        ∀ x ∈ Set.Ico u.1 u.2, atLevel E W h hD p x = atLevel E W h hD p u.1) ∧
      (∀ x : ℝ, x ∈ Set.Ico 0 L ↔ ∃ u ∈ P, x ∈ Set.Ico u.1 u.2) ∧
      (∫ x in Set.Ioo 0 L, atLevel E W h hD p x) =
        ∑ u ∈ P, (u.2-u.1)*atLevel E W h hD p u.1 := by
  obtain ⟨S,hs⟩ := price_thresholds E W h hD p
  rw [← integral_Ico_eq_integral_Ioo]
  refine split_integral _ S 0 L hL ?_ (fun x _ y _ => hs x y)
  apply IntegrableOn.of_bound (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)
    (price_measurable E W h hD p).aestronglyMeasurable (2*d)
  exact Filter.Eventually.of_forall fun w => by
    obtain ⟨ha,hb⟩ := at_bounds E W h hD p w
    rwa [Real.norm_eq_abs,abs_of_nonneg ha]

end BoundaryDomains.Bounds.Budget
