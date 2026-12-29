import Theoretical.Inverse.PaymentChecks.PrefixMultiple
import Theoretical.Inverse.AlgebraicPrice.PartialProduct

/-! # The displayed size and next-power estimates for each prefix -/

noncomputable section
namespace BoundaryDomains.Discount

open Finset
open scoped Classical

variable {W : Weights} {B : ℕ → Prop} {x : ℝ}

theorem Weights.cut_upper (W : Weights) (i : ℕ) :
    W.cutDenom i ≤ 2 * W.base ^ W.time i * (W.time i+1)^(i+1) := by
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∏ _j ∈ range (i+1), (W.time i+1) := by
      apply Finset.prod_le_prod
      intro j hj
      exact (W.fits j).trans (Nat.succ_le_succ
        (W.increasing.monotone (Nat.le_of_lt_succ (mem_range.mp hj))))
    _ = _ := by rw [prod_const,card_range]

theorem Weights.cut_common (W : Weights) (i : ℕ) :
    W.cutDenom i ≤ W.common (i+1) := by
  have h : 1 ≤ ∏ j ∈ range i, 2 * W.base ^ W.time j := by
    exact prod_pos (fun j _ => Nat.mul_pos (by decide) (Nat.pow_pos W.base_pos))
  rw [Weights.cutDenom,Weights.common]
  simp only [Weights.denom]
  rw [prod_mul_distrib]
  apply Nat.mul_le_mul_right
  rw [prod_range_succ]
  exact Nat.le_mul_of_pos_left _ h

theorem Weights.cut_power (W : Weights) (i : ℕ) :
    W.cutDenom i ^ (i+1) < W.base ^ W.time (i+1) := by
  have hu := Nat.pow_le_pow_left ((W.cut_common i).trans (W.common_le i)) (i+1)
  rw [← pow_mul] at hu
  apply hu.trans_lt
  refine Nat.pow_lt_pow_right W.radix (lt_of_lt_of_le ?_ (W.separation i))
  ring_nf
  omega

end BoundaryDomains.Discount
