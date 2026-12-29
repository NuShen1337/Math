import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # The positive spectral subspace of a difference of two squares -/

noncomputable section
namespace BoundaryDomains.Bounds.Inertia

open Module LinearMap
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {X Y Z : Type}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
variable {p : ℝ} {T : X →ₗ[ℝ] Z} {U : Y →ₗ[ℝ] Z} {H : Z →ₗ[ℝ] Z}

def difference (T : X →ₗ[ℝ] Z) (U : Y →ₗ[ℝ] Z) (p : ℝ) : Z →ₗ[ℝ] Z :=
  U ∘ₗ adjoint U - (1/p)^2 • (T ∘ₗ adjoint T)

def positive (H : Z →ₗ[ℝ] Z) : Submodule ℝ Z :=
  Submodule.span ℝ {v | ∃ a : ℝ, 0 < a ∧ H v = a • v}

def positiveIndex (H : Z →ₗ[ℝ] Z) : ℕ := finrank ℝ (positive H)

end BoundaryDomains.Bounds.Inertia
