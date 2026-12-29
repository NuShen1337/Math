import Theoretical.Bounds.ColumnPlacement.RowDeltas
import Theoretical.Foundations.Coefficients.Alignment
import Theoretical.Foundations.Corners.ResidualVertex

/-! # Partial isometries as means of two unitaries in the field -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

theorem unitary_pair (hf : Entries F A) (hp : IsProjection P) (hg : Entries F P) (h : Aᴴ * A = P) :
    ∃ U W : unitary (Square s), Entries F U.val ∧ Entries F W.val ∧
      A + A = U.val + W.val := by
  obtain ⟨U,hu,he⟩ := Alignment.align (F := F) (A := P) (B := A) hg hf
    (by rw [hp.hermitian,hp.idem,h])
  have hfU : Entries F U.val := hu
  refine ⟨U,U * (⟨Residual.reflect P,Residual.reflect_unitary hp⟩ : unitary (Square s)),hu,
    hfU.mul (C := Residual.reflect P) (Residual.reflection_field hg),?_⟩
  change A + A = U.val + U.val * (P+P-1)
  rw [mul_sub,mul_one,mul_add,he]
  abel

theorem placed_admissible {m : V → ℕ} {W : Bases m s} {T : Finset (Fin s)}
    (hf : ∀ i, Entries F (W i)) (hw : ∀ i, (W i)ᴴ * W i = 1)
    (a : Allocation k b T m) : Admissible F (placed W a) := by
  exact fun i j => unitary_pair (placed_entries hf a i j) (mask_proj _)
    (mask_entries _ _) (cell_gram hw a i j)

end BoundaryDomains.Bounds.Capacity
