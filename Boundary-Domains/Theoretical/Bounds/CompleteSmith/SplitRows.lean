import Statement.Bounds.CompleteSmith.SortedPivots
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Theoretical.Bounds.LocalIndex.LocalQuotient
import Theoretical.Bounds.Smith.MaxPole

/-! # An integral split surjection gives a product with its kernel -/

noncomputable section
namespace BoundaryDomains.Bounds.LocalIndex

open Finset Matrix Module
open scoped Classical Matrix
variable {d r p n : ℕ} {A : Block ℤ r d} {B : Block ℤ d r} {T : Block ℚ d d}

theorem split_surjection (h : A*B = 1) :
    ∃ f : (Fin d → ℤ) ≃ₗ[ℤ] (Fin r → ℤ) × A.mulVecLin.ker,
      ∀ x, (f x).1 = A *ᵥ x := by
  have hab (x : Fin r → ℤ) : A *ᵥ B *ᵥ x = x := by
    rw [mulVec_mulVec,h,one_mulVec]
  let f : (Fin d → ℤ) ≃ₗ[ℤ] (Fin r → ℤ) × A.mulVecLin.ker := {
    toFun := fun x => (A *ᵥ x,⟨x-B *ᵥ A *ᵥ x,by
      change A *ᵥ (x-B *ᵥ A *ᵥ x) = 0
      rw [mulVec_sub,hab,sub_self]⟩)
    invFun := fun y => B *ᵥ y.1 + y.2.val
    left_inv := fun x => add_sub_cancel _ _
    right_inv := by
      rintro ⟨u,v⟩
      have hv : A *ᵥ v.val = 0 := v.2
      refine Prod.ext ?_ (Subtype.ext ?_)
      · change A *ᵥ (B *ᵥ u + v.val) = u
        rw [mulVec_add,hab,hv,add_zero]
      change B *ᵥ u + v.val - B *ᵥ A *ᵥ (B *ᵥ u + v.val) = v.val
      rw [mulVec_add,hab,hv,add_zero,add_sub_cancel_left]
    map_add' := by
      intro x y
      refine Prod.ext (mulVec_add A x y) (Subtype.ext ?_)
      change x+y-B *ᵥ A *ᵥ (x+y) = x-B *ᵥ A *ᵥ x + (y-B *ᵥ A *ᵥ y)
      rw [mulVec_add,mulVec_add]
      abel
    map_smul' := by
      intro a x
      refine Prod.ext (mulVec_smul A a x) (Subtype.ext ?_)
      change a • x - B *ᵥ A *ᵥ (a • x) = a • (x-B *ᵥ A *ᵥ x)
      rw [mulVec_smul,mulVec_smul,smul_sub] }
  exact ⟨f,fun _ => rfl⟩

end BoundaryDomains.Bounds.LocalIndex
