import Statement.Bounds.Geometry.Definitions

/-! # Closed neighborhoods of a directed list of tests -/

noncomputable section
namespace BoundaryDomains.Bounds

open Finset Filter Topology
open scoped Classical ComplexOrder

variable {V : Type*} [Fintype V] {S : V → Finset V} {T : Finset (V × V)}

def closedTests (T : Finset (V × V)) (v : V) : Finset V :=
  univ.filter (fun w => w = v ∨ (v,w) ∈ T ∨ (w,v) ∈ T)

end BoundaryDomains.Bounds
