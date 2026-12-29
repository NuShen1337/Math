import Theoretical.Inverse.PredualMetric.Annihilator

/-! # The image of the tracial functionals is dense in the indicated predual -/

noncomputable section
namespace BoundaryDomains.Tracial

open Filter Topology TopologicalSpace
open scoped Classical

variable {R E : Type} [CStarAlgebra R] [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {τ : R →ₗ[ℂ] ℂ} {X Y : R}

theorem TracePairing.dense (P : TracePairing τ E) : DenseRange P.represent := by
  apply annihilator_dense
  intro f hf
  obtain ⟨Y,rfl⟩ := P.dual.surjective f
  have h := hf (star Y)
  rw [P.eval] at h
  have hy := P.faithful Y (by rw [squareTwo,h,Complex.zero_re])
  rw [hy,map_zero]

theorem TracePairing.norming (P : TracePairing τ E) (X : R) :
    ∃ Y, ‖Y‖ ≤ 1 ∧ τ (X*Y) = (‖P.represent X‖ : ℂ) := by
  obtain ⟨f,hf,he⟩ := exists_dual_vector'' ℂ (P.represent X)
  obtain ⟨Y,rfl⟩ := P.dual.surjective f
  rw [P.eval] at he
  exact ⟨Y,(P.dual.norm_map _).symm.le.trans hf,he⟩

theorem TracePairing.dual_bound (P : TracePairing τ E) (X Y : R) :
    ‖τ (X*Y)‖ ≤ ‖Y‖ * ‖P.represent X‖ := by
  rw [← P.eval,← P.dual.norm_map Y]
  exact (P.dual Y).le_opNorm _

end BoundaryDomains.Tracial
