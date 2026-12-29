import Theoretical.Inverse.FactorComparison.IsometryTrace

/-! # Trace limits preserve projection and partial-isometry equations -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ} {P Q V W X Y : R} {Z : ℕ → R}

theorem FiniteFactor.same_limit (F : FiniteFactor τ) {Z T : ℕ → R} (hz : LimitTwo τ Z V)
    (ht : LimitTwo τ T W) (he : ∀ i, Z i = T i) : V = W := by
  rw [funext he] at hz
  exact F.limit_single hz ht

theorem LimitTwo.projection (h : LimitTwo τ Z V) (F : FiniteFactor τ)
    (hp : ∀ i, IsStarProjection (Z i)) : IsStarProjection V :=
  ⟨F.same_limit (h.mul F h (fun i => F.proj_ball (hp i))) h
    (fun i => (hp i).isIdempotentElem.eq),
    F.same_limit (h.adjoint F) h (fun i => (hp i).isSelfAdjoint.star_eq)⟩

theorem LimitTwo.partial_map (h : LimitTwo τ Z V) (F : FiniteFactor τ)
    (hp : ∀ i, PartialMap (Z i)) : PartialMap V := by
  have hs := (h.adjoint F).mul F h (fun i => F.partial_ball (hp i).adjoint)
  exact F.partial_of_source (hs.projection F (fun i => (hp i).source_proj))

theorem FiniteFactor.nonzero_range (F : FiniteFactor τ) (h : V ≠ 0) : V*star V ≠ 0 := by
  intro hz
  have hv := F.vanish (X := star V) (by rwa [star_star])
  exact h (star_eq_zero.mp hv)

end BoundaryDomains.Tracial
