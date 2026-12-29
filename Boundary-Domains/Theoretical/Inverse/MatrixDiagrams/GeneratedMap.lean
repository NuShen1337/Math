import Theoretical.Inverse.MatrixDiagrams.CoordinateModel
import Theoretical.Inverse.MatrixDiagrams.DiagramRead
import Theoretical.Inverse.MatrixDiagrams.DirectedRank

/-! # From finite transfer to a star-ring homomorphism for an entire source -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem generated_map [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}
    (h : ModelsTransfer) (M : MatrixEmbedding τ) : MapsToRank R := by
  obtain ⟨b,T,hf,ht⟩ := trace_variables M
  obtain ⟨D,X,_,he⟩ := full_diagram h (relations b) (coordinate_model M b T hf ht)
  obtain ⟨φ,hφ⟩ := diagram_read (scalars D) b X he
  exact ⟨D,φ,hφ⟩

end BoundaryDomains.RankRing
