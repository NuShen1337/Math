import Theoretical.Inverse.DiscountCode.WeightCeiling

/-! # Precision can be chosen before any bit is known -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

variable {i j k n m r : ℕ} {W : Weights} {E B : ℕ → Prop}
  {x y : ℝ} {X : Oracle} {p q : ℚ}

theorem Weights.dyadic (W : Weights) (i : ℕ) :
    W.limit i ≤ (1/2:ℝ)^i := by
  have h : 2^i ≤ W.base^(W.time i) :=
    (Nat.pow_le_pow_left W.radix _).trans
      (Nat.pow_le_pow_right W.base_pos (show i ≤ W.time i from W.increasing.id_le i))
  rw [limit,div_pow,one_pow]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h)

theorem Weights.error (W : Weights) (i : ℕ) :
    (1/2:ℝ)^W.precision i ≤ (W.weight i:ℝ)/8 := by
  have h : 8*W.denom i ≤ 2^W.precision i := Nat.lt_two_pow_self.le
  rw [weight_cast,div_div,mul_comm (W.denom i:ℝ),div_pow,one_pow]
  have hd := W.denom_pos i
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h)

end BoundaryDomains.Discount
