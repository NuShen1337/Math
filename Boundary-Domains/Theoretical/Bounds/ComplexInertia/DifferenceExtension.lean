import Theoretical.Bounds.ComplexInertia.ComplexDimension
import Theoretical.Bounds.ComplexInertia.ExtendedSquares

/-! # The positive index of a complexified difference of Gram operators -/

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

variable [FiniteDimensional ℂ Z] [FiniteDimensional ℝ Z]

theorem complex_index (hs : ∀ x ∈ S, ∀ y ∈ S, ⟪x,y⟫_ℂ = (⟪x,y⟫_ℝ:ℂ))
    {T : X →ₗ[ℝ] Z} {U : Y →ₗ[ℝ] Z} (ht : ∀ x, T x ∈ S) (hu : ∀ y, U y ∈ S) (p : ℝ) :
    finrank ℂ (complexPositive (complexDifference T U p)) = positiveIndex (difference T U p) := by
  refine complex_dimension hs ?_ (extended_on_subspace hs ht hu p) (extended_support ht hu p)
  exact fun z => S.sub_mem (hu _) (S.smul_mem _ (ht _))

end BoundaryDomains.Bounds.Inertia
