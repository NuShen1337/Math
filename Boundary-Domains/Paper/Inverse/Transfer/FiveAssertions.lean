import Paper.Inverse.Obstruction.StrictProfiles
import Paper.Inverse.Transfer.SeparableFailure

/-! # Both directions of universal transfer, including the separable case -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem five_equivalent {w : Ultrafilter ℕ} (hw : (w:Filter ℕ) ≤ atTop) :
    (EqualEndpoints ↔ ModelsTransfer) ∧
    (ModelsTransfer ↔ MapsToRank (Tracial.Product w)) ∧
    (ModelsTransfer ↔ SeparableFactors) ∧
    (ModelsTransfer ↔ EmbeddableFactors) := by
  exact ⟨⟨graph_transfer,transfer_graphs⟩,
    ⟨fun h => all_to_fixed hw (all_factors h),source_transfer hw⟩,
    ⟨fun h => restrict_factors (all_factors h),separable_transfer hw⟩,
    ⟨all_factors,fun h => source_transfer hw (all_to_fixed hw h)⟩⟩

end BoundaryDomains.RankRing
