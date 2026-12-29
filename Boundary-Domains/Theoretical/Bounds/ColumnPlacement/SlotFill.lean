import Theoretical.Bounds.ColumnPlacement.ColumnMean
import Theoretical.Bounds.ColumnPlacement.PlacedGram
import Theoretical.Bounds.ColumnPlacement.CrossOrder
import Theoretical.Bounds.ColumnPlacement.ErrorMass

/-! # The two-sided matrix estimate after filling the columns -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

theorem slot_fill [Fintype V] {m : V → ℕ} {W : Bases m s} {T : Finset (Fin s)}
    {R : Table V s} (hp : Fits F G r R) (hf : ∀ i, Entries F (W i))
    (hw : ∀ i, (W i)ᴴ * W i = 1) (hv : ∀ i, R i * W i = W i) (a : Allocation k b T m) :
    Admissible F (placed W a) ∧ 0 ≤ defect G (placed W a) - gapBlock k T ∧
      defect G (placed W a) - gapBlock k T ≤
        ((Fintype.card (Edge G) : ℝ)*b^2*k^2*r^2) • (1 : Square s) := by
  refine ⟨placed_admissible hf hw a,?_⟩
  rw [defect,gram_gap hw a,add_sub_cancel_left]
  exact total_edges G _ (placed_cross hp hw hv a)

end BoundaryDomains.Bounds.Capacity
