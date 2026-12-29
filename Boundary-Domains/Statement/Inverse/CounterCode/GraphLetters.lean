import Statement.Inverse.CounterCode.CommonRows
import Statement.Inverse.DiagramInput.GraphJob
import Statement.Foundations.EffectiveGraphs.GraphEdge

/-! # Graph input as a finite sequence of requests -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

open Effective

def graphTests (G : Graph) :=
  shifts G.n ++ squares G.n ++ pairRows G.n G.edge Request.edge

def graphWord (G : Graph) := composeRow (graphTests G) G.n

end BoundaryDomains.Counter
