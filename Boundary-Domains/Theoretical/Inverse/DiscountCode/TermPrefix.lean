import Theoretical.Inverse.DiscountCode.TermBound
import Theoretical.Inverse.DiscountCode.TailFraction

/-! # A bit is recovered by comparing with half its own weight -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

variable {i j k n m r : ℕ} {W : Weights} {E B : ℕ → Prop}
  {x y : ℝ} {X : Oracle} {p q : ℚ}

theorem Tracks.approx (h : Tracks W B x) (i : ℕ) :
    |(W.prefixSum B i:ℝ)-x| ≤ (1/2:ℝ)^i := by
  rw [abs_sub_comm,abs_of_nonneg (h i).1]
  exact (h i).2.trans (W.dyadic i)

theorem Tracks.present (h : Tracks W B x) (he : B i) :
    (W.prefixSum B i:ℝ)+(W.weight i:ℝ) ≤ x := by
  have ht := sub_nonneg.mp (h (i+1)).1
  rw [prefix_add,term_yes W he,Rat.cast_add] at ht
  exact ht

theorem Tracks.absent (h : Tracks W B x) (he : ¬B i) :
    x-(W.prefixSum B i:ℝ) ≤ (W.weight i:ℝ)/8 := by
  have ht := (h (i+1)).2.trans (W.remainder i)
  rw [prefix_add,term_no W he,add_zero] at ht
  exact ht

theorem Tracks.strict_tail (h : Tracks W B x) (hb : ∀ i, ∃ j ≥ i, B j) (i : ℕ) :
    (W.prefixSum B i:ℝ)<x := by
  obtain ⟨j,hj,hb'⟩ := hb i
  have ht : (W.prefixSum B i:ℝ) ≤ (W.prefixSum B j:ℝ) := by exact_mod_cast prefix_mono W B hj
  have hp : 0 < (W.weight j:ℝ) := by exact_mod_cast W.weight_pos j
  exact ht.trans_lt ((lt_add_of_pos_right _ hp).trans_le (h.present hb'))

end BoundaryDomains.Discount
