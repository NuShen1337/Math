import Theoretical.Inverse.DiscountCode.PriceBound

/-! # Exponential upper bounds with a common base -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

variable {i j k n m r : ℕ} {W : Weights} {E B : ℕ → Prop}
  {x y : ℝ} {X : Oracle} {p q : ℚ}

theorem Weights.denom_bound (W : Weights) (i : ℕ) :
    W.denom i ≤ W.base^(2*(W.time i+1)) := by
  rw [denom,two_mul (W.time i+1),pow_add]
  exact Nat.mul_le_mul (W.initial_bound i) (W.slots_bound i)

theorem Weights.room (W : Weights) (i : ℕ) :
    3+2*(W.time i+1) ≤ W.time (i+1) := by
  have h : 2^3 ≤ (i+2)^3 := Nat.pow_le_pow_left (by omega) _
  have hh := (Nat.mul_le_mul_right (W.time i+1) h).trans (W.separation i)
  norm_num at hh
  omega

theorem Weights.next_bound (W : Weights) (i : ℕ) :
    8*W.denom i ≤ W.base^W.time (i+1) := by
  calc
    _ ≤ W.base^3 * W.base^(2*(W.time i+1)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left W.radix 3) (W.denom_bound i)
    _ = _ := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right W.base_pos (W.room i)

end BoundaryDomains.Discount
