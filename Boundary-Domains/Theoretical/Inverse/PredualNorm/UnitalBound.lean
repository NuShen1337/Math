import Theoretical.Inverse.PredualMetric.NormControls

/-! # Contractivity estimates for the trace and its represented translations -/

noncomputable section
namespace BoundaryDomains.Tracial

open Filter Topology TopologicalSpace
open scoped Classical

variable {R E : Type} [CStarAlgebra R] [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {τ : R →ₗ[ℂ] ℂ} {X Y : R}

open scoped CStarAlgebra
variable [PartialOrder R] [StarOrderedRing R]

theorem TracePairing.trace_bound (P : TracePairing τ E) (X : R) : ‖τ X‖ ≤ ‖X‖ := by
  have h := P.dual_bound 1 X
  rw [one_mul] at h
  have hu := P.upper 1
  rw [squareTwo,star_one,one_mul,P.normalized,Complex.one_re,Real.sqrt_one] at hu
  exact h.trans (mul_le_of_le_one_right (norm_nonneg _) hu)

theorem TracePairing.represent_bound (P : TracePairing τ E) (X : R) :
    ‖P.represent X‖ ≤ ‖X‖ := by
  obtain ⟨Y,hy,he⟩ := P.norming X
  have hu := P.trace_bound (X*Y)
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_norm] at hu
  exact hu.trans ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hy))

end BoundaryDomains.Tracial
