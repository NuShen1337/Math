import Statement.Inverse.DiscountCode.Weights
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # The prefix denominator with one common radix power -/

noncomputable section
namespace BoundaryDomains.Discount

open Finset
open scoped Classical

variable {W : Weights} {B : ℕ → Prop} {x : ℝ}

def Weights.cutDenom (W : Weights) (i : ℕ) : ℕ :=
  2 * W.base ^ W.time i * ∏ j ∈ range (i+1), W.slots j

end BoundaryDomains.Discount
