import Statement.Inverse.FiniteTrace.FactorDataII

/-! # A nested partition into pieces of equal trace -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

variable {R : Type} [Ring R] [StarRing R] [PartialOrder R]

structure TraceGrid (τ : R → ℂ) (n : ℕ) where
  level : ℕ → R
  projection : ∀ k ≤ n, IsStarProjection (level k)
  size : ∀ k ≤ n, (τ (level k)).re = k / (n:ℝ)
  sorted : ∀ i j, i ≤ j → j ≤ n → level i ≤ level j
  first : level 0 = 0
  last : level n = 1

def TraceGrid.piece {τ : R → ℂ} {n : ℕ} (D : TraceGrid τ n) (i : Fin n) : R :=
  D.level (i.val+1) - D.level i.val

end BoundaryDomains.Tracial
