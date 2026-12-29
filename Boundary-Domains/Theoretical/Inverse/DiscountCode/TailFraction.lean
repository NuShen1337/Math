import Theoretical.Inverse.DiscountCode.TimingGain

/-! # The remaining terms weigh at most one eighth of the current payment -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

variable {i j k n m r : ℕ} {W : Weights} {E B : ℕ → Prop}
  {x y : ℝ} {X : Oracle} {p q : ℚ}

theorem Weights.remainder (W : Weights) (i : ℕ) :
    W.limit (i+1) ≤ (W.weight i:ℝ)/8 := by
  have h := W.next_bound i
  have hd := W.denom_pos i
  rw [limit,weight_cast,div_div,mul_comm (W.denom i:ℝ)]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h)

end BoundaryDomains.Discount
