import Statement.Inverse.EffectiveCubic.PathNumbering
import Statement.Inverse.EffectiveCubic.MatchingSearch
import Statement.Inverse.EffectiveCubic.PlugNumbering

/-! # A connected cubic graph and the integer added to every strict value -/

namespace BoundaryDomains.CodeGraph

open Cubic

/-- The first component contains the vertex count and complete adjacency test.
The second component is the shift in the objective, independent of the field and order. -/
def Diagram.cubic (D : Diagram) (r : ℕ) : Diagram × ℕ :=
  let k := max r 3
  let H := D.paths k
  (H.seal (fullPairs k),D.pathCost k + H.plugCost (portSize k))

end BoundaryDomains.CodeGraph
