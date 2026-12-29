import Statement.Foundations.EffectiveGraphs.GraphCombinators
import Statement.Foundations.Safe.PredicatesForCuts

/-! # Two explicit graph transformations -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

structure UnitGraph where
  graph : Graph
  cap : ℕ
  values : Clip.unitValues graph.G cap

def UnitGraph.branch (U : UnitGraph) (H : Graph) (k M : ℕ) : Graph :=
  (H.union (U.graph.copies k)).join (Graph.empty M)

/-- The choice k = n + 1 works simultaneously for every nonnegative integer p. -/
def UnitGraph.mass (U : UnitGraph) (H : Graph) (p : ℕ) := p + (H.n+1)*U.cap

def UnitGraph.raise (U : UnitGraph) (H : Graph) (p : ℕ) : Graph :=
  U.branch H (H.n+1) (U.mass H p)

def UnitGraph.reverse (U : UnitGraph) (T : Graph) (m : ℕ) : Graph :=
  (T.union (Graph.empty U.cap)).join (U.graph.union (Graph.empty m))

end BoundaryDomains.Effective
