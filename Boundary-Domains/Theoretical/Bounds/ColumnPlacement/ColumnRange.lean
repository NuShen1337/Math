import Theoretical.Bounds.ColumnPlacement.RowDeltas
import Theoretical.Foundations.Tables.Compactness

/-! # Each placed block has image in its assigned vertex range and norm at most one -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

variable {m : V → ℕ} {W : Bases m s} {T : Finset (Fin s)}

theorem placed_range {R : Table V s} (hw : ∀ i, R i * W i = W i)
    (a : Allocation k b T m) (i : V) (j : Slot b k) :
    R i * placed W a i j = placed W a i j := by
  ext x y
  by_cases hy : y ∈ T
  · let p := a (j.2,⟨y,hy⟩)
    simp only [Matrix.mul_apply,placed,of_apply,dite_eq_left hy]
    change (∑ z, R i x z * place W p i j.1 z) = place W p i j.1 x
    by_cases h : p.1 = i ∧ p.2.1 = j.1
    · have he := congrArg (fun M : Block ℂ s (m p.1) => M x p.2.2) (hw p.1)
      rw [show R p.1 = R i by rw [h.1]] at he
      simpa [Matrix.mul_apply,place,h] using he
    · simp [place,h]
  · simp [Matrix.mul_apply,placed,hy]

theorem placed_norm (hw : ∀ i, (W i)ᴴ * W i = 1)
    (a : Allocation k b T m) (i : V) (j : Slot b k) : ‖placed W a i j‖ ≤ 1 := by
  have he := l2_opNorm_conjTranspose_mul_self (placed W a i j)
  rw [cell_gram hw a] at he
  have h := (mask_proj (occupied a i j.1 j.2)).norm_le_one
  nlinarith

end BoundaryDomains.Bounds.Capacity
