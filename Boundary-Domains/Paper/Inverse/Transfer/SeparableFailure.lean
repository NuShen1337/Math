import Paper.Inverse.Separable.SeparableTransfer
import Paper.Inverse.MatrixDiagrams.ProductUniversal
import Paper.Inverse.Transfer.RejectModels

/-! # Two distinct obstructions for the separability assertions -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem separable_fails {w : Ultrafilter ℕ} (hw : (w:Filter ℕ) ≤ atTop) :
    ¬SeparableFactors := by
  exact fun h => models_fail (separable_transfer hw h)

end BoundaryDomains.RankRing
