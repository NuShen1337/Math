import Statement.Inverse.MatrixDiagrams.TraceRealization
import Theoretical.Inverse.RankIdeal.RankStar

/-! # Rank embeddability with and without the separable-predual condition -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

def EmbeddableFactors : Prop :=
  ∀ (R : Type) [Ring R] [StarRing R] [Algebra ℂ R] (τ : R → ℂ),
    Tracial.FiniteFactor τ → Nonempty (MatrixEmbedding τ) → MapsToRank R

def SeparableFactors : Prop :=
  ∀ (R : Type) [Ring R] [StarRing R] [Algebra ℂ R] (τ : R → ℂ),
    Tracial.FiniteFactor τ → Tracial.TwoSeparable τ → Nonempty (MatrixEmbedding τ) → MapsToRank R

end BoundaryDomains.RankRing
