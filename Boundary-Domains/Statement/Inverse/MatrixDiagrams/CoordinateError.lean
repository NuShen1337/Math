import Statement.Inverse.FiniteTrace.FactorDataII

/-! # Coordinate errors defining equality in a tracial matrix ultraproduct -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

def negligible (w : Ultrafilter I) {D : I → ℕ} (A : ∀ i, Square (D i)) : Prop :=
  Tendsto (fun i => hsSquare (A i)) (w : Filter I) (𝓝 0)

end BoundaryDomains.RankRing
