import Theoretical.Bounds.ColumnPlacement.SlotDeltas
import Theoretical.Bounds.ColumnPlacement.CutMask

/-! # The input projection of one block -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

variable {m : V → ℕ} {W : Bases m s} {T : Finset (Fin s)}

theorem cell_gram (hw : ∀ i, (W i)ᴴ * W i = 1)
    (a : Allocation k b T m) (i : V) (j : Slot b k) :
    (placed W a i j)ᴴ * placed W a i j = mask (occupied a i j.1 j.2) := by
  ext x y
  rw [Matrix.mul_apply,mask,diagonal_apply]
  by_cases hx : x ∈ T
  · by_cases hy : y ∈ T
    · simp only [conjTranspose_apply,placed,of_apply,dite_eq_left hx,dite_eq_left hy,place_inner hw,
        EmbeddingLike.apply_eq_iff_eq,Prod.mk.injEq,Subtype.mk.injEq,occupied,mem_filter]
      by_cases he : x = y
      · subst y
        simp [hx]
      · simp [he]
    · have he : x ≠ y := by rintro rfl;contradiction
      simp [placed,hy,he]
  · simp [placed,hx,occupied]

end BoundaryDomains.Bounds.Capacity
