import Statement.Bounds.Inertia.InertiaData

/-! # Complexification in orthonormal real coordinates -/

noncomputable section
namespace BoundaryDomains.Bounds.Inertia

open Module LinearMap Complex
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {X Y Z : Type}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
variable [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]

abbrev Coordinates (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] :=
  EuclideanSpace ℂ (Fin (finrank ℝ X))

variable [InnerProductSpace ℝ Z]

def extendMap (T : X →ₗ[ℝ] Z) : Coordinates X →ₗ[ℂ] Z where
  toFun x := ∑ i, x i • T (stdOrthonormalBasis ℝ X i)
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp [smul_smul,Finset.smul_sum]

def complexPositive (B : Z →ₗ[ℂ] Z) : Submodule ℂ Z :=
  Submodule.span ℂ {z | ∃ a : ℝ, 0 < a ∧ B z = (a:ℂ) • z}

variable [FiniteDimensional ℂ Z]

def complexDifference (T : X →ₗ[ℝ] Z) (U : Y →ₗ[ℝ] Z) (p : ℝ) : Z →ₗ[ℂ] Z :=
  extendMap U ∘ₗ adjoint (extendMap U) -
    (((1/p)^2 : ℝ) : ℂ) • (extendMap T ∘ₗ adjoint (extendMap T))

end BoundaryDomains.Bounds.Inertia
