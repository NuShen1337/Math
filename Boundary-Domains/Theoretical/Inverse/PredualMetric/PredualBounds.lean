import Theoretical.Inverse.PredualMetric.NormControls

/-! # Both metrics induce the same uniform structure on the unit ball -/

noncomputable section
namespace BoundaryDomains.Tracial

open Filter Topology TopologicalSpace
open scoped Classical

variable {R E : Type} [CStarAlgebra R] [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {τ : R →ₗ[ℂ] ℂ} {X Y : R}

open scoped CStarAlgebra
variable [PartialOrder R] [StarOrderedRing R]

theorem TracePairing.bounds (P : TracePairing τ E) (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) :
    ‖P.represent X - P.represent Y‖ ≤ Real.sqrt (squareTwo τ (X-Y)) ∧
      Real.sqrt (squareTwo τ (X-Y)) ≤ Real.sqrt (2*‖P.represent X - P.represent Y‖) := by
  rw [← map_sub]
  have hh : ‖X-Y‖ ≤ 2 := (norm_sub_le X Y).trans (by linarith)
  exact ⟨P.upper _,Real.sqrt_le_sqrt ((P.lower _).trans
    (mul_le_mul_of_nonneg_right hh (norm_nonneg _)))⟩

end BoundaryDomains.Tracial
