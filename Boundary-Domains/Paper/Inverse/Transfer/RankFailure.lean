import Paper.Inverse.Transfer.PolynomialMap
import Paper.Inverse.Transfer.SeparationWitness

/-! # The fixed source cannot map into any rank ultraproduct -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem source_fails {w : Ultrafilter ℕ} (hw : (w:Filter ℕ) ≤ atTop) :
    ¬MapsToRank (Tracial.Product w) := by
  exact fun h => models_fail (source_transfer hw h)

end BoundaryDomains.RankRing
