import Statement.Bounds.Sparse.Graph

/-! # The all-ones matrix and its off-diagonal multiplicities -/

noncomputable section
namespace BoundaryDomains.Bounds.Weighted

open Finset Filter Topology
open scoped Classical ComplexOrder

variable {k : ℕ}

def whole (k : ℕ) : Block ℝ k k := Matrix.of fun _ _ => 1

def allPorts (i j : Fin k) : ℕ := if i = j then 0 else 1

end BoundaryDomains.Bounds.Weighted
