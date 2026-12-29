import Theoretical.Inverse.PredualMetric.PairingRange

/-! # Pointwise normality of the trace translates supplies linear coordinates -/

noncomputable section
namespace BoundaryDomains.Tracial

open Filter Topology TopologicalSpace
open scoped Classical

variable {R E : Type} [CStarAlgebra R] [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {τ : R →ₗ[ℂ] ℂ} {X Y : R}

theorem trace_coordinates (L : R ≃ₗᵢ[ℂ] StrongDual ℂ E)
    (h : ∀ X : R, ∃ x : E, ∀ Y, L Y x = τ (X*Y)) :
    ∃ T : R →ₗ[ℂ] E, ∀ X Y, L Y (T X) = τ (X*Y) := by
  choose r hr using h
  have ha (X Z : R) : r (X+Z) = r X + r Z := by
    apply strong_dual_ext
    intro f
    obtain ⟨Y,rfl⟩ := L.surjective f
    rw [map_add,hr,hr,hr,add_mul,map_add]
  have hc (z : ℂ) (X : R) : r (z • X) = z • r X := by
    apply strong_dual_ext
    intro f
    obtain ⟨Y,rfl⟩ := L.surjective f
    rw [map_smul,hr,hr,smul_mul_assoc,map_smul]
  exact ⟨⟨⟨r,ha⟩,hc⟩,hr⟩

end BoundaryDomains.Tracial
