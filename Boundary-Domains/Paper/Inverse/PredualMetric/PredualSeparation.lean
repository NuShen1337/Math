import Theoretical.Inverse.PredualMetric.DenseOperators
import Theoretical.Inverse.PredualMetric.DenseTraces
import Theoretical.Inverse.PredualMetric.BallEquality

/-! # Separability of a predual and of the tracial unit ball -/

noncomputable section
namespace BoundaryDomains.Tracial

open Filter Topology TopologicalSpace
open scoped Classical

variable {R E : Type} [CStarAlgebra R] [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {τ : R →ₗ[ℂ] ℂ} {X Y : R}

open scoped CStarAlgebra
variable [PartialOrder R] [StarOrderedRing R]

theorem predual_iff (P : TracePairing τ E) :
    SeparableSpace E ↔ ∃ X : ℕ → R, (∀ i, ‖X i‖ ≤ 1) ∧
      ∀ Y, ‖Y‖ ≤ 1 → ∀ ε : ℝ, 0 < ε → ∃ i, squareTwo τ (Y-X i) < ε := by
  exact ⟨P.dense_operators,fun ⟨X,_,h⟩ => P.dense_traces X h⟩

theorem predual_two (P : TracePairing τ E) :
    SeparableSpace E ↔ TwoSeparable τ := by
  rw [predual_iff P]
  simp only [P.ball_iff,TwoSeparable]

end BoundaryDomains.Tracial
