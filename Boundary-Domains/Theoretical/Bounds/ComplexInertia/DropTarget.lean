import Theoretical.Bounds.ComplexInertia.RestrictedInertia

/-! # Target restriction for the difference of two Gram operators -/

noncomputable section
namespace BoundaryDomains.Bounds.Inertia

open Module LinearMap
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {X Y Z : Type}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

theorem drop_target {S : Submodule ℝ Z} {T : X →ₗ[ℝ] Z} {U : Y →ₗ[ℝ] Z}
    (ht : ∀ x, T x ∈ S) (hu : ∀ y, U y ∈ S) (p : ℝ) :
    positiveIndex (difference (T.codRestrict S ht) (U.codRestrict S hu) p) =
      positiveIndex (difference T U p) := by
  apply supported_index
  · exact fun _ => S.sub_mem (hu _) (S.smul_mem _ (ht _))
  intro x
  simp only [difference,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    restricted_adjoint,Submodule.coe_sub,Submodule.coe_smul_of_tower,LinearMap.codRestrict_apply]

end BoundaryDomains.Bounds.Inertia
