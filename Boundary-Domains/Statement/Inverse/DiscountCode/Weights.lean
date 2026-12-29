import Statement.Foundations.Oracle.OracleData
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

/-! # Computable integer data for the discount series -/

noncomputable section
namespace BoundaryDomains.Discount

open Effective Finset
open scoped Classical

structure Weights where
  base : ℕ
  time : ℕ → ℕ
  slots : ℕ → ℕ
  radix : 2 ≤ base
  positive : ∀ i, 0 < slots i
  fits : ∀ i, slots i ≤ time i + 1
  increasing : StrictMono time
  separation : ∀ i, (i+2)^3*(time i+1) ≤ time (i+1)
  timeRun : Run Zero time
  slotRun : Run Zero slots

variable (W : Weights)

def Weights.denom (i : ℕ) : ℕ := 2*W.base^(W.time i)*W.slots i

def Weights.weight (i : ℕ) : ℚ := 1/(W.denom i:ℚ)

def Weights.precision (i : ℕ) := 8*W.denom i

def Weights.limit (i : ℕ) := 1/(W.base:ℝ)^(W.time i)

end BoundaryDomains.Discount
