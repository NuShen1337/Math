import Statement.Bounds.Sparse.WeightData

/-! # Hard edges oriented by their two row indices -/

noncomputable section
namespace BoundaryDomains.Bounds.Weighted

open Finset Worst
open scoped Classical

variable {k : ℕ} {w : Fin k → Fin k → ℕ}

def hardNeighbors (G : Test (↥(labels w)) 2 21) (x : ↥(labels w)) :=
  (G.adj x).filter fun y => G.fixed x y = true

def matchingEdges (G : Test (↥(labels w)) 2 21) : Finset (Label k × Label k) :=
  ((univ : Finset (↥(labels w) × ↥(labels w))).filter fun e =>
    e.2 ∈ hardNeighbors G e.1 ∧ e.1.val.1 < e.2.val.1).image fun e => (e.1.val,e.2.val)

def rowPair (e : Label k × Label k) : Fin k × Fin k := (e.1.1,e.2.1)

end BoundaryDomains.Bounds.Weighted
