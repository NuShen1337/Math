import Statement.Inverse.DiscountCode.Weights

/-! # Prefix values and their certified tail bound -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

variable (W : Weights) (B : ℕ → Prop)

def Weights.term (i : ℕ) := if B i then W.weight i else 0

def Weights.prefixSum (n : ℕ) : ℚ := ∑ i ∈ range n, W.term B i

def Tracks (x : ℝ) : Prop :=
  ∀ n, 0 ≤ x-(W.prefixSum B n:ℝ) ∧ x-(W.prefixSum B n:ℝ) ≤ W.limit n

def interlace (E : ℕ → Prop) (i : ℕ) := i%2=0 ∨ E (i/2)

end BoundaryDomains.Discount
