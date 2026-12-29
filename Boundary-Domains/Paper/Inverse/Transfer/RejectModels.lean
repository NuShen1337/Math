import Paper.Inverse.Transfer.GraphTransfer
import Paper.Inverse.Transfer.RejectGraphs
import Paper.Inverse.Transfer.RankFailure

/-! # The graph and rational-list obstructions hold at the same fixed source -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem three_obstructions {w : Ultrafilter ℕ} (hw : (w:Filter ℕ) ≤ atTop) :
    ¬EqualEndpoints ∧ ¬ModelsTransfer ∧ ¬MapsToRank (Tracial.Product w) := by
  exact ⟨graphs_fail,models_fail,source_fails hw⟩

end BoundaryDomains.RankRing
