import Statement.Inverse.DiscountCode.BitSeries
import Mathlib.NumberTheory.Transcendental.Liouville.Basic

/-! # The common cost and its oracle interpretation -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

def prize (W : Weights) (B : ℕ → Prop) (ρ : ℚ) (i : ℕ) : ℝ :=
  if B i then (ρ:ℝ)^W.time i / (2^(W.time i+1)*(W.slots i:ℝ)) else 0

def quoted (W : Weights) (B : ℕ → Prop) (ρ : ℚ) :=
  2 + 1/(2-(ρ:ℝ)) - ∑' i, prize W B ρ i

structure Price (E : ℕ → Prop) (x : ℝ) : Prop where
  lower : 2 ≤ x
  upper : x < 3
  semicomputable : Lists Zero (fun r : ℚ => x < (r:ℝ))
  degree : ∀ X : Oracle, Reads X x ↔ Computes X E
  liouville : Liouville x

end BoundaryDomains.Discount
