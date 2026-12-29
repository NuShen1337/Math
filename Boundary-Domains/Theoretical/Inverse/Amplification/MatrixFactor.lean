import Theoretical.Inverse.Amplification.MatrixCenter
import Theoretical.Inverse.TraceRange.TraceSmall
import Theoretical.Inverse.Amplification.MatrixAction
import Theoretical.Inverse.Amplification.MatrixLimits

/-! # Finite matrix amplifications of a tracial factor -/

noncomputable section
namespace BoundaryDomains.Tracial

open scoped Classical

open Matrix

variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}

theorem FiniteFactor.amplify (F : FiniteFactor τ) (K : Type) [Fintype K] [Nonempty K] :
    FiniteFactor (matrixTrace τ K) := by
  exact ⟨F.matrix_scalarStar,F.matrix_normalized,F.matrix_add,F.matrix_linear,
    F.matrix_star,F.matrix_cyclic,F.matrix_nonneg,F.matrix_faithful,F.matrix_bounded,
    F.matrix_complete,F.matrix_center,small_from_range F.matrix_traces⟩

end BoundaryDomains.Tracial
