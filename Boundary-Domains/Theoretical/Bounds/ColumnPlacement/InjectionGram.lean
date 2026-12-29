import Theoretical.Bounds.ColumnPlacement.SlotDeltas
import Theoretical.Bounds.ColumnPlacement.CutMask

/-! # The full Gram matrix of the injection -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

variable {m : V → ℕ} {W : Bases m s} {T : Finset (Fin s)}

theorem placed_gram [Fintype V] (hw : ∀ i, (W i)ᴴ * W i = 1)
    (a : Allocation k b T m) (h l : Fin k) :
    gram (placed W a) h l = if h = l then mask T else 0 := by
  ext x y
  simp only [gram,Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,placed,of_apply]
  by_cases hx : x ∈ T
  · by_cases hy : y ∈ T
    · simp only [dite_eq_left hx,dite_eq_left hy,assigned_inner hw,EmbeddingLike.apply_eq_iff_eq,
        Prod.mk.injEq,Subtype.mk.injEq]
      by_cases he : h = l <;> simp [he,mask,diagonal_apply,hx]
    · have hxy : x ≠ y := by rintro rfl;contradiction
      by_cases he : h = l <;> simp [he,hy,mask,hxy]
  · by_cases he : h = l <;> simp [he,hx,mask,diagonal_apply]

end BoundaryDomains.Bounds.Capacity
