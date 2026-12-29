import Theoretical.Inverse.MixedApproximation.RectangularImages
import Paper.Inverse.Comparison.SupportComparison

/-! # The support trace is the rank limit for each algebraic rectangular polynomial -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Filter Topology Tracial
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}
variable {D : Tower} {φ : R →+* D.Space} {X : I → R} {U : I → D.Rows}

theorem support_rank_limit [Fintype J] [Fintype K] (F : FiniteFactor τ)
    (hφ : PreservesStar φ)
    (hs : ∀ z, IsAlgebraic ℚ z → φ (algebraMap ℂ R z) = algebraMap ℂ D.Space z)
    (hu : ∀ v, D.reduce (U v) = φ (X v)) (p : Matrix J K (WordSum I))
    (hp : ∀ j k, AlgebraicWords (p j k)) :
    ∃ P : Matrix K K R, Supports (rectangularValue X p) P ∧
      Tendsto (fun i => ((flat (rectangularValue (fun v => U v i) p)).rank : ℝ) / D.ord i)
        (D.ω : Filter D.index) (𝓝 (mtrace τ P)) := by
  obtain ⟨P,hP,hr⟩ := mapped_support F hφ (rectangularValue X p)
  exact ⟨P,hP,hr ▸ rectangular_rank_limit hφ hs hu p hp⟩

end BoundaryDomains.RankRing
