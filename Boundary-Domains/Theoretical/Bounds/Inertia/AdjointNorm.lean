import Statement.Bounds.Inertia.InertiaData

/-! # The adjoint has the same bound and the residual takes values in the omitted space -/

noncomputable section
namespace BoundaryDomains.Bounds.Inertia

open Module LinearMap
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {X Y Z : Type}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
variable {p : ℝ} {T : X →ₗ[ℝ] Z} {U : Y →ₗ[ℝ] Z} {H : Z →ₗ[ℝ] Z}

theorem adjoint_bound (A : X →ₗ[ℝ] Y) (hp : 0 ≤ p) (h : ∀ x, ‖A x‖ ≤ p*‖x‖) :
    ‖(adjoint A).toContinuousLinearMap‖ ≤ p := by
  rw [adjoint_toContinuousLinearMap,LinearIsometryEquiv.norm_map]
  exact ContinuousLinearMap.opNorm_le_bound _ hp h

theorem remainder_range {S : Submodule ℝ Z} {A : X →ₗ[ℝ] Y}
    (h : ∀ z ∈ Sᗮ, A (adjoint T z) = adjoint U z) :
    LinearMap.range (U - T ∘ₗ adjoint A) ≤ S := by
  rintro _ ⟨y,rfl⟩
  apply (show Sᗮᗮ ≤ S by rw [Submodule.orthogonal_orthogonal])
  rw [Submodule.mem_orthogonal]
  intro z hz
  rw [LinearMap.sub_apply,LinearMap.comp_apply,inner_sub_right,
    ← adjoint_inner_left U,← adjoint_inner_left T,
    adjoint_inner_right,h z hz,sub_self]

end BoundaryDomains.Bounds.Inertia
