import Theoretical.Inverse.AlgebraicPrice.PartialProduct

/-! # The following gap dominates every prescribed power of the denominator -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

variable {i j k n m r : ℕ} {W : Weights} {E B : ℕ → Prop}
  {x y : ℝ} {X : Oracle} {p q : ℚ}

theorem cubic_room (hq : q.den ≤ i) (hn : n ≤ i) (t : ℕ) :
    (q.den+2*(t+1)*(i+1))*n < (i+2)^3*(t+1) := by
  calc
    _ ≤ (i+2*(t+1)*(i+1))*i :=
      Nat.mul_le_mul (Nat.add_le_add_right hq _) hn
    _ < _ := by ring_nf; omega

theorem Weights.dominates (W : Weights) (hq : q.den ≤ i) (hn : n ≤ i) :
    W.combined q i ^ n < W.base^W.time (i+1) := by
  apply lt_of_le_of_lt (Nat.pow_le_pow_left (W.combined_le q i) n)
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right W.radix ((cubic_room hq hn _).trans_le (W.separation i))

theorem Weights.limit_lt (W : Weights) (hq : q.den ≤ i) (hn : n ≤ i) :
    W.limit (i+1) < 1 / (W.combined q i:ℝ)^n := by
  have hd := W.combined_gt q i
  exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast W.dominates hq hn)

end BoundaryDomains.Discount
