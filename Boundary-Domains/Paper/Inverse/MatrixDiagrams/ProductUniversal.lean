import Paper.Inverse.MatrixDiagrams.AllFactors
import Paper.Inverse.MatrixDiagrams.SourceEmbedding
import Paper.Inverse.Transfer.RankFailure

/-! # Specializing the unrestricted factor assertion to the fixed product -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

open Tracial

theorem all_to_fixed {w : Ultrafilter ℕ} (hw : (w:Filter ℕ) ≤ atTop)
    (h : EmbeddableFactors) : MapsToRank (Product w) := by
  apply h _ _ (fixed_factor w hw)
  exact source_embedding hw (AlgHom.id ℂ _) Function.injective_id (fun _ => rfl)

theorem all_fail {w : Ultrafilter ℕ} (hw : (w:Filter ℕ) ≤ atTop) :
    ¬EmbeddableFactors := by
  exact fun h => source_fails hw (all_to_fixed hw h)

end BoundaryDomains.RankRing
