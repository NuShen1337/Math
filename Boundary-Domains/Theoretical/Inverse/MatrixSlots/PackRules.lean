import Theoretical.Inverse.MatrixSlots.PackedGrid
import Theoretical.Inverse.TraceGate.SlotCount

/-! # The domain and range projections in the slot comparison -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem pack_zone (k l d : ℕ) : IsProjection (packGrid k d (zone (Square d) k l)) := by
  apply pack_proj
  · rw [zone,diagonal_conjTranspose]
    congr 1
    funext i
    rw [Pi.star_apply]
    split <;> simp
  · rw [zone,diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp

theorem pack_repeat (k : ℕ) {P : Square d} (hp : IsProjection P) :
    IsProjection (packGrid k d (repeatSlot k P)) := by
  apply pack_proj
  · rw [repeatSlot,diagonal_conjTranspose]
    congr 1
    funext i
    exact hp.hermitian
  · rw [repeatSlot,diagonal_mul_diagonal]
    simp only [hp.idem]

end BoundaryDomains.RankRing
