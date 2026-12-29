import Theoretical.Inverse.AlgebraicPrice.PartialFraction
import Theoretical.Inverse.DiscountCode.WeightCeiling

/-! # Growth of the product denominator in the final timestamp -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

variable {i j k n m r : ℕ} {W : Weights} {E B : ℕ → Prop}
  {x y : ℝ} {X : Oracle} {p q : ℚ}

theorem Weights.common_le (W : Weights) (i : ℕ) :
    W.common (i+1) ≤ W.base^(2*(W.time i+1)*(i+1)) := by
  calc
    _ ≤ ∏ _j ∈ range (i+1), W.base^(2*(W.time i+1)) := by
      apply Finset.prod_le_prod
      intro j hj
      have hi : W.time j ≤ W.time i := W.increasing.monotone
        (Nat.le_of_lt_succ (mem_range.mp hj))
      exact (W.denom_bound j).trans (Nat.pow_le_pow_right W.base_pos (by omega))
    _ = _ := by rw [prod_const,card_range,← pow_mul]

theorem Weights.combined_le (W : Weights) (q : ℚ) (i : ℕ) :
    W.combined q i ≤ W.base^(q.den+2*(W.time i+1)*(i+1)) := by
  rw [pow_add]
  exact Nat.mul_le_mul (W.pow_floor _).le (W.common_le i)

end BoundaryDomains.Discount
