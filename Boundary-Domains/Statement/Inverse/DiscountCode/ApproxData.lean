import Statement.Inverse.DiscountCode.BitSeries

/-! # A product denominator for all payments in a prefix -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

def Weights.common (W : Weights) (n : ℕ) := ∏ i ∈ range n, W.denom i

def Weights.combined (W : Weights) (q : ℚ) (i : ℕ) := q.den * W.common (i+1)

end BoundaryDomains.Discount
