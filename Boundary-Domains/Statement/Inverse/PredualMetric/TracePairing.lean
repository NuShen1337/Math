import Statement.Inverse.FiniteTrace.FactorDataII
import Mathlib.Analysis.CStarAlgebra.Classes

/-! # A represented predual and a faithful normal tracial state -/

noncomputable section
namespace BoundaryDomains.Tracial

open Filter Topology TopologicalSpace
open scoped Classical

variable {R E : Type} [CStarAlgebra R] [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {τ : R →ₗ[ℂ] ℂ} {X Y : R}

structure TracePairing (τ : R →ₗ[ℂ] ℂ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  dual : R ≃ₗᵢ[ℂ] StrongDual ℂ E
  represent : R →ₗ[ℂ] E
  eval : ∀ X Y, dual Y (represent X) = τ (X*Y)
  normalized : τ 1 = 1
  adjoint : ∀ X, τ (star X) = star (τ X)
  cyclic : ∀ X Y, τ (X*Y) = τ (Y*X)
  nonneg : ∀ X, 0 ≤ squareTwo τ X
  faithful : ∀ X, squareTwo τ X = 0 → X = 0

end BoundaryDomains.Tracial
