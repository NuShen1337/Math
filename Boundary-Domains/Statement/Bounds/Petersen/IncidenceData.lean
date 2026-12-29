import Statement.Bounds.Petersen.Pairs
import Statement.Bounds.Weights.CompleteWeights

/-! # The incidence matrix of the ten two-element subsets and the associated weight -/

noncomputable section
namespace BoundaryDomains.Bounds.Petersen

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix

def occurs (i : Fin 10) (a : Fin 5) : ℕ :=
  if pick i 0 = a ∨ pick i 1 = a then 1 else 0

def incidence : Block ℝ 10 5 := Matrix.of fun i a => (occurs i a:ℝ)

def basic : Block ℝ 10 10 := Matrix.of fun i j => (single i j:ℝ)

end BoundaryDomains.Bounds.Petersen
