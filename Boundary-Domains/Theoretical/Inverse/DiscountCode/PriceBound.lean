import Theoretical.Inverse.DiscountCode.WeightFloor
import Mathlib.Tactic.GCongr

/-! # A time bound also bounds the number of slots -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

variable {i j k n m r : ℕ} {W : Weights} {E B : ℕ → Prop}
  {x y : ℝ} {X : Oracle} {p q : ℚ}

theorem Weights.pow_floor (W : Weights) (n : ℕ) : n < W.base^n := by
  exact (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left W.radix n)

theorem Weights.slots_bound (W : Weights) (i : ℕ) :
    W.slots i ≤ W.base^(W.time i+1) := by
  exact (W.fits i).trans (W.pow_floor _).le

theorem Weights.initial_bound (W : Weights) (i : ℕ) :
    2*W.base^W.time i ≤ W.base^(W.time i+1) := by
  rw [pow_succ,mul_comm 2]
  exact Nat.mul_le_mul_left _ W.radix

end BoundaryDomains.Discount
