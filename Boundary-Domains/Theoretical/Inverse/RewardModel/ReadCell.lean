import Theoretical.Inverse.RewardModel.OddShifts
import Theoretical.Inverse.RewardModel.ProbeAverage

/-! # All the reflected answer projections are read without error -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : Game n q}

theorem read_cell [NeZero n] {f : Fin n → Square d} (h : ∀ i, IsProjection (f i))
    (i : Fin n) :
    answersAt (slotProjection d (0 : Fin n)) (cycleStep d n) (Residual.reflect (bank f)) i =
      place 0 (f i) := by
  rw [answersAt,sensor_sign (bank_proj h),read_slot,Matrix.mul_assoc,bank_read,
    ← Matrix.mul_assoc,slot_self,Matrix.one_mul]

theorem canonical [NeZero n] {f : Fin n → Square d} (h : ∀ i, IsProjection (f i))
    (hf : ∀ i, Entries F (f i)) :
    Registers F (slotProjection d (0 : Fin n)) (cycleStep d n) (Residual.reflect (bank f)) :=
  ⟨slot_isProjection _ _,cycle_unitary _ _,Residual.reflect_unitary (bank_proj h),
    Entries.mul (slot_field _ _ _) (slot_star_field _ _ _),cycle_field _ _ _,
    Residual.reflection_field (bank_entries hf)⟩

end BoundaryDomains.Payment
