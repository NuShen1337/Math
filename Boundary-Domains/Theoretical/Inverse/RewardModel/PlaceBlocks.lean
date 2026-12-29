import Statement.Inverse.RewardModel.SlotData
import Theoretical.Inverse.Division.Slot
import Theoretical.Foundations.Coefficients.EntryAlgebra

/-! # A slot preserves adjoints, products, fields and sums -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : Game n q}

theorem place_unit (i : Fin n) (d : ℕ) : place i (1 : Square d) = slotProjection d i := by
  rw [place,Matrix.mul_one,slotProjection]

theorem place_mul (i : Fin n) (A B : Square d) :
    place i A * place i B = place i (A*B) := by
  unfold place
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (slot d i)ᴴ,
    slot_self,Matrix.mul_one,Matrix.mul_assoc _ A B]

theorem place_star (i : Fin n) (A : Square d) : (place i A)ᴴ = place i Aᴴ := by
  rw [place,conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,
    place,Matrix.mul_assoc]

theorem place_proj (i : Fin n) (h : IsProjection A) : IsProjection (place i A) :=
  ⟨by rw [place_star,h.hermitian],by rw [place_mul,h.idem]⟩

theorem place_entries (i : Fin n) (h : Entries F A) : Entries F (place i A) :=
  Entries.mul (Entries.mul (slot_field _ _ _) h) (slot_star_field _ _ _)

theorem place_sum (i : Fin n) (s : Finset I) (f : I → Square d) :
    ∑ j ∈ s, place i (f j) = place i (∑ j ∈ s, f j) := by
  simp only [place,Matrix.mul_sum,Matrix.sum_mul]

theorem place_zero (i : Fin n) (d : ℕ) : place i (0 : Square d) = 0 := by
  simp [place]

end BoundaryDomains.Payment
