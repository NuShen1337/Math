import Statement.Inverse.Phases.PeriodData

/-! # Actions on marked subspaces and their coordinate matrices -/

noncomputable section
namespace BoundaryDomains.Phase

open Matrix Finset RootTable
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n k : ℕ} {K : Type} [Field K]

open Module
variable {E : Type} [AddCommGroup E] [Module K E]

abbrev Plane (K E : Type) [Field K] [AddCommGroup E] [Module K E] (k : ℕ) :=
  {L : Submodule K E // finrank K L = k}

def grass (K : Type) [Field K] (n k : ℕ) : ℕ :=
  Nat.card (Plane K (Fin n → K) k)

def moved (g : E ≃ₗ[K] E) (L : Plane K E k) : Plane K E k :=
  ⟨L.val.map g.toLinearMap,(g.submoduleMap L.val).finrank_eq.symm.trans L.property⟩

variable [FiniteDimensional K E]

def basis (L : Plane K E k) : (Fin k → K) ≃ₗ[K] L.val :=
  (Module.finBasisOfFinrankEq K L.val L.property).equivFun.symm

def embed (L : Plane K E k) : (Fin k → K) →ₗ[K] E :=
  L.val.subtype.comp (basis L).toLinearMap

def transport (g : E ≃ₗ[K] E) (L : Plane K E k) :
    (Fin k → K) ≃ₗ[K] (Fin k → K) :=
  ((basis L).trans (g.submoduleMap L.val)).trans (basis (moved g L)).symm

def phaseEntry (χ : Kˣ →* unitary ℂ) (g : E ≃ₗ[K] E) (L : Plane K E k) :
    unitary ℂ := χ (LinearEquiv.det (transport g L))

def onPlanes (k : ℕ) (χ : Kˣ →* unitary ℂ) (g : E ≃ₗ[K] E) :
    Matrix (Plane K E k) (Plane K E k) ℂ :=
  Matrix.of fun i j => if i = moved g j then (phaseEntry χ g j).val else 0

end BoundaryDomains.Phase
