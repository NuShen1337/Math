import Theoretical.Bounds.ComplexInertia.ScalarExtension

/-! # The extended square acts like the real square on its real image -/

noncomputable section
namespace BoundaryDomains.Bounds.Inertia

open Module LinearMap Complex
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {X Y Z : Type}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
variable [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
variable [InnerProductSpace ℝ Z] [IsScalarTower ℝ ℂ Z]
variable {S : Submodule ℝ Z} {A : Z →ₗ[ℝ] Z} {B : Z →ₗ[ℂ] Z}

variable [FiniteDimensional ℂ Z]

theorem extended_on_subspace [FiniteDimensional ℝ Z]
    (hs : ∀ x ∈ S, ∀ y ∈ S, ⟪x,y⟫_ℂ = (⟪x,y⟫_ℝ:ℂ))
    {T : X →ₗ[ℝ] Z} {U : Y →ₗ[ℝ] Z} (ht : ∀ x, T x ∈ S) (hu : ∀ y, U y ∈ S)
    (p : ℝ) (w : Z) (hw : w ∈ S) : complexDifference T U p w = difference T U p w := by
  simp only [complexDifference,difference,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.comp_apply]
  rw [extended_adjoint T w (fun x => hs _ (ht x) _ hw),
    extended_adjoint U w (fun y => hs _ (hu y) _ hw),
    map_of_real_coordinate,map_of_real_coordinate,real_scalar]

theorem extended_support {T : X →ₗ[ℝ] Z} {U : Y →ₗ[ℝ] Z}
    (ht : ∀ x, T x ∈ S) (hu : ∀ y, U y ∈ S) (p : ℝ) (w : Z) :
    ∃ x ∈ S, ∃ y ∈ S, complexDifference T U p w = x + I • y := by
  obtain ⟨x,y,hx⟩ := extended_range T (adjoint (extendMap T) w)
  obtain ⟨u,v,hu'⟩ := extended_range U (adjoint (extendMap U) w)
  let c := (1/p)^2
  refine ⟨_,S.sub_mem (hu u) (S.smul_mem c (ht x)),_,S.sub_mem (hu v) (S.smul_mem c (ht y)),?_⟩
  simp only [complexDifference,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.comp_apply,hx,hu',real_scalar,c,smul_add,smul_sub]
  rw [smul_comm I ((1/p)^2)]
  abel

end BoundaryDomains.Bounds.Inertia
