import Paper.Inverse.PredualNorm.PredualFormula
import Theoretical.Inverse.PredualMetric.TraceCoordinates

/-! # The criterion for any represented predual and normal tracial state -/

noncomputable section
namespace BoundaryDomains.Tracial

open Filter Topology TopologicalSpace
open scoped Classical

variable {R E : Type} [CStarAlgebra R] [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {τ : R →ₗ[ℂ] ℂ} {X Y : R}

open scoped CStarAlgebra
variable [PartialOrder R] [StarOrderedRing R]

theorem normal_trace_criterion (L : R ≃ₗᵢ[ℂ] StrongDual ℂ E)
    (hn : ∀ X : R, ∃ x : E, ∀ Y, L Y x = τ (X*Y))
    (hu : τ 1 = 1) (ha : ∀ X, τ (star X) = star (τ X))
    (hc : ∀ X Y, τ (X*Y) = τ (Y*X))
    (hp : ∀ X, 0 ≤ squareTwo τ X) (hf : ∀ X, squareTwo τ X = 0 → X = 0) :
    (SeparableSpace E ↔ TwoSeparable τ) ∧
    ∃ T : R →ₗ[ℂ] E, (∀ X Y, L Y (T X) = τ (X*Y)) ∧ DenseRange T ∧
      (∀ X, ‖T X‖ = (τ (CFC.sqrt (star X * X))).re) ∧
      ∀ X Y, ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 →
        ‖T X-T Y‖ ≤ Real.sqrt (squareTwo τ (X-Y)) ∧
        Real.sqrt (squareTwo τ (X-Y)) ≤ Real.sqrt (2*‖T X-T Y‖) := by
  obtain ⟨T,hT⟩ := trace_coordinates L hn
  let P : TracePairing τ E := ⟨L,T,hT,hu,ha,hc,hp,hf⟩
  obtain ⟨he,hd,_,hs⟩ := predual_separation P
  exact ⟨hs,T,hT,hd,he,fun _ _ hx hy => P.bounds hx hy⟩

end BoundaryDomains.Tracial
