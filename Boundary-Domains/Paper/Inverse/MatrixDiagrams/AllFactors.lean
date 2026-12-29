import Theoretical.Inverse.MatrixDiagrams.GeneratedMap
import Paper.Inverse.Transfer.UniversalStatements

/-! # The transfer construction requires no countability assumption -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem all_factors (h : ModelsTransfer) : EmbeddableFactors := by
  rintro R _ _ _ τ _ ⟨M⟩
  exact generated_map h M

theorem restrict_factors (h : EmbeddableFactors) : SeparableFactors := by
  exact fun R _ _ _ τ hf _ hm => h R τ hf hm

end BoundaryDomains.RankRing
