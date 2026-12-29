import Statement.Inverse.DiscountCode.Weights

/-! # Bounds for the denominator of a single payment -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

variable {i j k n m r : ℕ} {W : Weights} {E B : ℕ → Prop}
  {x y : ℝ} {X : Oracle} {p q : ℚ}

theorem Weights.base_pos (W : Weights) : 0 < W.base := by
  have := W.radix
  omega

theorem Weights.denom_floor (W : Weights) (i : ℕ) : 2 ≤ W.denom i := by
  have hp := W.base_pos
  have hs := W.positive i
  have ha : 0 < W.base^W.time i := by positivity
  unfold denom
  nlinarith

theorem Weights.denom_pos (W : Weights) (i : ℕ) : 0 < W.denom i := by
  exact lt_of_lt_of_le (by decide : 0<2) (W.denom_floor i)

theorem Weights.weight_pos (W : Weights) (i : ℕ) : 0 < W.weight i := by
  unfold weight
  have := W.denom_pos i
  positivity

theorem Weights.weight_cast (W : Weights) (i : ℕ) :
    (W.weight i:ℝ)=1/(W.denom i:ℝ) := by
  simp [weight]

end BoundaryDomains.Discount
