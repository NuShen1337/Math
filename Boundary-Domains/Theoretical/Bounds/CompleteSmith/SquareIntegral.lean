import Theoretical.Bounds.CompleteSmith.SquareCompletion

/-! # Completing both factors simultaneously in any prescribed pivot order -/

noncomputable section
namespace BoundaryDomains.Bounds.LocalIndex

open Finset Matrix Module
open scoped Classical Matrix
variable {d r p n : ℕ} {A : Block ℤ r d} {B : Block ℤ d r} {T : Block ℚ d d}

theorem square_integral {X : Block ℤ d d} (D : Factors X r) (σ : Equiv.Perm (Fin r)) :
    r ≤ d ∧ ∃ (U V : (Block ℤ d d)ˣ),
      U.val * X * V.val = diagonal (extendPivots d (D.pivot ∘ σ)) := by
  have hl : D.leftᵀ * D.readᵀ = 1 := by rw [← transpose_mul,D.left_inv,transpose_one]
  obtain ⟨hr,W,hw⟩ := complete_rows hl σ
  obtain ⟨_,V,hv⟩ := complete_rows D.right_inv σ
  obtain ⟨U,hu⟩ := (isUnit_transpose W.val).mpr W.isUnit
  let Y := diagonal (extendPivots d (D.pivot ∘ σ))
  have recov : U.val * Y * V.val = X := by
    rw [← D.recover]
    ext i j
    conv_lhs => rw [Matrix.mul_apply]
    conv_rhs => rw [Matrix.mul_apply]
    simp only [Y,mul_diagonal]
    symm
    rw [← Equiv.sum_comp σ]
    refine Fintype.sum_of_injective _ (Fin.castLE_injective hr) _ _ ?_ ?_
    · intro k hk
      have hk' : ¬ k.val < r := fun h => hk ⟨⟨k.val,h⟩,rfl⟩
      simp [extendPivots,hk']
    · intro k
      rw [hu,transpose_apply,hw,transpose_apply,hv]
      simp [extendPivots,k.isLt]
  refine ⟨hr,U⁻¹,V⁻¹,?_⟩
  conv_lhs => rw [← recov]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul,
    Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one]

end BoundaryDomains.Bounds.LocalIndex
