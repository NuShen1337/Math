import Statement.Inverse.Phases.RealizationData
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Period budgets and the logarithmic scale of an error window -/

noncomputable section
namespace BoundaryDomains.Phase

open Finset Filter Topology Real RootTable
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n k d : ℕ} {u t : ℝ}

def pool (p n : ℕ) : Finset ℕ := (Nat.primesLE n).filter fun m => 5 ≤ m ∧ m ≠ p

def budget (p n : ℕ) : ℕ := ∏ m ∈ pool p n, size p m ^ (36*m)

def cutoff (t : ℝ) : ℕ := ⌈16*Real.log (1/t)⌉₊

def rate (t : ℝ) : ℝ := Real.log (1/t)^3 / Real.log (Real.log (1/t))

def factor (p : ℕ) : ℝ := (Real.log 4 + 1)*36*17^3*Real.log p

end BoundaryDomains.Phase
