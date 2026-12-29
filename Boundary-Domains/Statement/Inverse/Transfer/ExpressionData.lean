import Statement.Inverse.Transfer.UniversalData

/-! # Evaluation with coefficients supplied by a unital scalar homomorphism -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

def ringValue [Ring R] [StarRing R] (c : ℂ →+* R) (X : I → R) : Expr I → R
  | .var i => X i
  | .const r => c (r:ℂ)
  | .mul f g => ringValue c X f * ringValue c X g
  | .add f g => ringValue c X f + ringValue c X g
  | .adj f => star (ringValue c X f)

end BoundaryDomains.RankRing
