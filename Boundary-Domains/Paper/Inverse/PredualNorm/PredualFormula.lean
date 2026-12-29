import Theoretical.Inverse.PredualNorm.TraceNormComparison
import Theoretical.Inverse.PredualNorm.PolarEstimate
import Paper.Inverse.PredualMetric.PredualSeparation

/-! # The tracial predual norm and the equivalence of separability criteria -/

noncomputable section
namespace BoundaryDomains.Tracial

open Filter Topology TopologicalSpace
open scoped Classical

variable {R E : Type} [CStarAlgebra R] [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {τ : R →ₗ[ℂ] ℂ} {X Y : R}

open scoped CStarAlgebra
variable [PartialOrder R] [StarOrderedRing R]

theorem TracePairing.formula (P : TracePairing τ E) (X : R) :
    ‖P.represent X‖ = (τ (CFC.sqrt (star X * X))).re := by
  let A := CFC.sqrt (star X * X)
  have ha : 0 ≤ A := CFC.sqrt_nonneg _
  have he : A*A = star X*X := CFC.sqrt_mul_sqrt_self _ (star_mul_self_nonneg X)
  have hi : ∀ n, |‖P.represent X‖ - ‖P.represent A‖| ≤ cutLevel n := by
    intro n
    obtain ⟨U,hu,hx,hy⟩ := polar_approximation ha he n
    have hs : ‖star U‖ ≤ 1 := by rwa [norm_star]
    exact abs_le.mpr ⟨by linarith [P.compare hs A X],by linarith [P.compare hu X A]⟩
  have hl := ge_of_tendsto cutLevel_tendsto (Eventually.of_forall hi)
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp hl)).trans (P.positive_norm ha)

theorem predual_separation (P : TracePairing τ E) :
    (∀ X, ‖P.represent X‖ = (τ (CFC.sqrt (star X * X))).re) ∧
    DenseRange P.represent ∧
    (∀ X Y, ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 →
      (τ (CFC.sqrt (star (X-Y) * (X-Y)))).re ≤ Real.sqrt (squareTwo τ (X-Y)) ∧
      Real.sqrt (squareTwo τ (X-Y)) ≤
        Real.sqrt (2*(τ (CFC.sqrt (star (X-Y) * (X-Y)))).re)) ∧
    (SeparableSpace E ↔ TwoSeparable τ) := by
  refine ⟨P.formula,P.dense,?_,predual_two P⟩
  intro X Y hx hy
  have h := P.bounds hx hy
  rw [← map_sub,P.formula] at h
  exact h

end BoundaryDomains.Tracial
