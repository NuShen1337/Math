import Statement.Inverse.GraphMinimum.PairTests

/-! # The paired list counts vertex residuals only once -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

abbrev PairTest (I : Type) := I ⊕ (I × I) ⊕ (I × I)

def paired (E F : I → I → Prop) : PairTest I → Expr (I × Bool)
  | .inl i => deficit false i
  | .inr (.inl p) => twoEdges E false p
  | .inr (.inr p) => twoEdges F true p

def meetList (G : V → V → Prop) (H : W → W → Prop) :=
  paired (fiber G W) (along H V)

end BoundaryDomains.Minimum
