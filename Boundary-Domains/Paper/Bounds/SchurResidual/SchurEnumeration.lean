import Paper.Bounds.SchurResidual.EnumeratedEdge
import Paper.Bounds.TriangularGrid.EnumeratedValue

/-! # Exact capped search with the Schur verifier and the original trial count -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix FiniteTest Finset
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator
variable {W : Type} {d b p q D B : ℕ}

open scoped ENat

variable [Fintype W] [DecidableEq W] (E : W → W → Prop) [DecidableRel E]

theorem grid_enumeration (D B p : ℕ) (hq : 0 < q) :
    (gridSearch E p q D B:ℝ) = budgetValue E D B ((p:ℝ)/q) ∧
      Fintype.card (TriangleGrid.Trial W D B) ≤
        D*B*(2*B+1)^(Fintype.card W * D * (D+1) / 2) := by
  rw [grid_eq]
  exact TriangleGrid.enumeration E D B p hq

end BoundaryDomains.Bounds.Schur
