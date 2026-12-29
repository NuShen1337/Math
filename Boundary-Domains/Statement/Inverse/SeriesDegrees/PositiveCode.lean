import Statement.Inverse.SeriesGraph.OneSeries
import Statement.Foundations.EffectiveGraphs.GraphCombinators

/-! # A total enumeration of nonempty finite graphs -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

open Controller Finset

def positiveList (i : ℕ) : Graph :=
  if (read i : Graph).n = 0 then Graph.empty 1 else read i

end BoundaryDomains.Effective
