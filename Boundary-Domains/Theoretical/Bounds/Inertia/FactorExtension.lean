import Statement.Bounds.Inertia.InertiaData

/-! # Extending a factor on an image by zero on its orthogonal complement -/

noncomputable section
namespace BoundaryDomains.Bounds.Inertia

open Module LinearMap
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {X Y Z : Type}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
variable {p : ℝ} {T : X →ₗ[ℝ] Z} {U : Y →ₗ[ℝ] Z} {H : Z →ₗ[ℝ] Z}

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ Y] in
theorem extend_bound (A : Z →ₗ[ℝ] X) (D : Z →ₗ[ℝ] Y)
    (hp : 0 ≤ p) (h : ∀ z, ‖D z‖ ≤ p*‖A z‖) :
    ∃ B : X →ₗ[ℝ] Y, (∀ x, ‖B x‖ ≤ p*‖x‖) ∧ ∀ z, B (A z) = D z := by
  obtain ⟨L,hL⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have hl (u : LinearMap.range A) : A (L u) = (u:X) :=
    congrArg Subtype.val (DFunLike.congr_fun hL u)
  let B := D ∘ₗ L ∘ₗ (LinearMap.range A).orthogonalProjectionOnto.toLinearMap
  refine ⟨B,fun x => ?_,fun z => ?_⟩
  · let u := (LinearMap.range A).orthogonalProjectionOnto x
    have hb := h (L u)
    rw [hl] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left
      ((LinearMap.range A).norm_orthogonalProjectionOnto_apply_le x) hp)
  · have he := h (L (A.rangeRestrict z) - z)
    rw [map_sub,map_sub,hl,show (A.rangeRestrict z : X) = A z from rfl,sub_self,norm_zero,mul_zero] at he
    change D (L ((LinearMap.range A).orthogonalProjectionOnto (A.rangeRestrict z : X))) = _
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    exact sub_eq_zero.mp (norm_eq_zero.mp (he.antisymm (norm_nonneg _)))

end BoundaryDomains.Bounds.Inertia
