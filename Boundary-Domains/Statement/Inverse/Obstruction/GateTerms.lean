import Statement.Inverse.Obstruction.GateBody

/-! # A single indexed rational system for the graph -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

def gateChecks (G : I → I → Prop) (q : I → ℕ) (k : ℕ) :
    GateTest I k → Expr (GateVar I k)
  | (v,.inl _) => difference (signTerm v) (.adj (signTerm v))
  | (v,.inr (.inl (i,j))) => zoneTerm v (q v) i j
  | (v,.inr (.inr (.inl (i,j)))) => rangeTerm v i j
  | (v,.inr (.inr (.inr u))) => gateEdge G u v

end BoundaryDomains.RankRing
