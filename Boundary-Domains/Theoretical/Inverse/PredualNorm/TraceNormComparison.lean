import Theoretical.Inverse.PredualNorm.PositiveTraceNorm

/-! # Both translation norms contract under left multiplication -/

noncomputable section
namespace BoundaryDomains.Tracial

open Filter Topology TopologicalSpace
open scoped Classical

variable {R E : Type} [CStarAlgebra R] [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {τ : R →ₗ[ℂ] ℂ} {X Y : R}

theorem TracePairing.left_contraction (P : TracePairing τ E) (hx : ‖X‖ ≤ 1) (Y : R) :
    ‖P.represent (X*Y)‖ ≤ ‖P.represent Y‖ := by
  obtain ⟨Z,hz,he⟩ := P.norming (X*Y)
  have hh : ‖Z*X‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hx).trans hz)
  rw [mul_assoc,P.cyclic X, mul_assoc] at he
  have hv := P.dual_bound Y (Z*X)
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_norm] at hv
  exact hv.trans (mul_le_of_le_one_left (norm_nonneg _) hh)

variable [PartialOrder R] [StarOrderedRing R]

theorem TracePairing.compare (P : TracePairing τ E) (hx : ‖X‖ ≤ 1) (Y Z : R) :
    ‖P.represent Y‖ ≤ ‖Y-X*Z‖ + ‖P.represent Z‖ := by
  have h := P.represent_bound (Y-X*Z)
  rw [map_sub] at h
  exact (norm_le_norm_sub_add _ _).trans
    (add_le_add h (P.left_contraction hx _))

end BoundaryDomains.Tracial
