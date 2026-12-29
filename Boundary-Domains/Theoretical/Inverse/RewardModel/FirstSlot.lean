import Theoretical.Inverse.RewardModel.PlaceBlocks
import Theoretical.Inverse.Division.CycleStep

/-! # Reading the diagonal blocks of a cyclic assignment -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : Game n q}

theorem bank_read (f : Fin n → Square d) (j : Fin n) :
    bank f * slot d j = slot d j * f j := by
  rw [bank,Matrix.sum_mul,sum_eq_single j]
  · rw [place,Matrix.mul_assoc,slot_self,Matrix.mul_one]
  · intro i _ h
    rw [place,Matrix.mul_assoc,slot_ortho,ite_eq_right h,Matrix.mul_zero]
  · simp

theorem bank_proj {f : Fin n → Square d} (h : ∀ i, IsProjection (f i)) :
    IsProjection (bank f) := by
  constructor
  · rw [bank,conjTranspose_sum]
    exact sum_congr rfl fun i _ => (place_proj i (h i)).hermitian
  · apply slot_ext
    intro i
    rw [Matrix.mul_assoc,bank_read,← Matrix.mul_assoc,bank_read,
      Matrix.mul_assoc,(h i).idem]

theorem bank_entries {f : Fin n → Square d} (h : ∀ i, Entries F (f i)) :
    Entries F (bank f) :=
  Entries.sum _ (fun i _ => place_entries i (h i))

end BoundaryDomains.Payment
