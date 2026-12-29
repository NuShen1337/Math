import Statement.Inverse.DiscountCode.BitSeries

/-! # A rational comparison for the next bit -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

variable (W : Weights) (name : ℕ → ℚ)

def Weights.accepts (i : ℕ) (v : ℚ) : Prop :=
  v + W.weight i/2 < name (W.precision i)

def Weights.update (i : ℕ) (v : ℚ) :=
  v + if W.accepts name i v then W.weight i else 0

end BoundaryDomains.Discount
