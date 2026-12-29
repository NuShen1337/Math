import Theoretical.Inverse.MatrixSlots.CellBounds
import Theoretical.Inverse.Averages.MeanBuild

/-! # Two unitaries per matrix entry -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem slot_units {P : Square d} (hp : IsProjection P)
    (hl : l ≤ k) (he : l*d ≤ k*P.rank) :
    ∃ T : Fin k → Fin k → Table Bool d, (∀ i j, Feasible .complex (T i j)) ∧
      ∃ X : SlotBox k d, Xᴴ*X=zone (Square d) k l ∧ repeatSlot k P * X=X ∧
      ∀ i j, Short.half (T i j false) (T i j true) = X i j := by
  obtain ⟨X,hx,hy⟩ := slot_witness hp hl he
  choose T ht hu using fun i j => Short.realize_midpoint (slot_contraction hx i j)
  exact ⟨T,ht,X,hx,hy,hu⟩

end BoundaryDomains.RankRing
