import Theoretical.Bounds.ColumnPlacement.InjectionGram
import Theoretical.Foundations.Corners.ResidualVertex

/-! # The Gram part of the energy is a multiple of a coordinate complement -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

theorem gram_gap [Fintype V] {m : V → ℕ} {W : Bases m s} {T : Finset (Fin s)}
    (hw : ∀ i, (W i)ᴴ * W i = 1) (a : Allocation k b T m) :
    (∑ h, ∑ l, (residue (placed W a) h l)ᴴ * residue (placed W a) h l) = gapBlock k T := by
  have he (h l : Fin k) : (residue (placed W a) h l)ᴴ * residue (placed W a) h l =
      if h = l then 1 - mask T else 0 := by
    by_cases hl : h = l
    · rw [residue,placed_gram hw,ite_eq_left hl,ite_eq_left hl,ite_eq_left hl]
      rw [← neg_sub,conjTranspose_neg,neg_mul_neg,
        (Residual.complement (mask_proj T)).hermitian,(Residual.complement (mask_proj T)).idem]
    · simp [residue,placed_gram hw,hl]
  simp only [he,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,Fintype.card_fin,gapBlock]

end BoundaryDomains.Bounds.Capacity
