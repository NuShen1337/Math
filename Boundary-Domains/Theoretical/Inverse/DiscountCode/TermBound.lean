import Statement.Inverse.DiscountCode.BitSeries
import Theoretical.Inverse.DiscountCode.WeightFloor

/-! # Order and exact value of each bit payment -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

variable {i j k n m r : ℕ} {W : Weights} {E B : ℕ → Prop}
  {x y : ℝ} {X : Oracle} {p q : ℚ}

theorem term_nonneg (W : Weights) (B : ℕ → Prop) (i : ℕ) : 0 ≤ W.term B i := by
  by_cases h : B i
  · simpa [Weights.term,h] using (W.weight_pos i).le
  simp [Weights.term,h]

theorem term_yes (W : Weights) (h : B i) : W.term B i=W.weight i := by
  simp [Weights.term,h]

theorem term_no (W : Weights) (h : ¬B i) : W.term B i=0 := by
  simp [Weights.term,h]

theorem prefix_add (W : Weights) (B : ℕ → Prop) (i : ℕ) :
    W.prefixSum B (i+1)=W.prefixSum B i + W.term B i := by
  exact sum_range_succ _ i

theorem prefix_mono (W : Weights) (B : ℕ → Prop) : Monotone (W.prefixSum B) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [prefix_add]
  exact le_add_of_nonneg_right (term_nonneg W B i)

end BoundaryDomains.Discount
