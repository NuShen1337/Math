import Statement.Bounds.Inertia.InertiaData

/-! # An input summand in the kernel may be removed before taking adjoints -/

noncomputable section
namespace BoundaryDomains.Bounds.Inertia

open Module LinearMap
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {X Y Z : Type}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

theorem restrict_complement {S : Submodule ℝ Y} {U : Y →ₗ[ℝ] Z}
    (hu : ∀ y ∈ S, U y = 0) (z : Z) :
    (adjoint (U.domRestrict Sᗮ) z : Y) = adjoint U z := by
  have hz : adjoint U z ∈ Sᗮ := by
    apply (Submodule.mem_orthogonal _ _).mpr
    intro y hy
    rw [adjoint_inner_right,hu y hy,inner_zero_left]
  have hv : adjoint (U.domRestrict Sᗮ) z = (⟨adjoint U z,hz⟩ : Sᗮ) := by
    apply ext_inner_left ℝ
    intro x
    rw [adjoint_inner_right]
    exact (adjoint_inner_right U x z).symm
  rw [hv]

theorem drop_source {S : Submodule ℝ Y} {U : Y →ₗ[ℝ] Z} (hu : ∀ y ∈ S, U y = 0)
    (T : X →ₗ[ℝ] Z) (p : ℝ) :
    difference T (U.domRestrict Sᗮ) p = difference T U p := by
  ext z
  simp only [difference,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.domRestrict_apply,
    restrict_complement hu]

end BoundaryDomains.Bounds.Inertia
