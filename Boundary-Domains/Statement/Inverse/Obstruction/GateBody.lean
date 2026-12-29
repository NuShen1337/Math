import Statement.Inverse.Obstruction.GateOps

/-! # Entries of the two slot equations and the projected edge -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

def signTerm (v : I) : Expr (GateVar I k) := .var (.inl v)

def gateMean (v : I) : Expr (GateVar I k) := midpoint (.const 1) (signTerm v)

def slotTerm (v : I) (i j : Fin k) : Expr (GateVar I k) :=
  midpoint (.var (.inr (v,i,j,false))) (.var (.inr (v,i,j,true)))

def zoneTerm (v : I) (l : ℕ) (i j : Fin k) : Expr (GateVar I k) :=
  difference (addFamily fun a : Fin k => .mul (.adj (slotTerm v a i)) (slotTerm v a j))
    (.const (if i = j ∧ i.val < l then 1 else 0))

def rangeTerm (v : I) (i j : Fin k) : Expr (GateVar I k) :=
  difference (.mul (gateMean v) (slotTerm v i j)) (slotTerm v i j)

def gateEdge (G : I → I → Prop) (u v : I) : Expr (GateVar I k) :=
  if G u v then .mul (gateMean u) (gateMean v) else .const 0

end BoundaryDomains.RankRing
