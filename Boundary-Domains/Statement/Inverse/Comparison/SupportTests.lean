import Statement.Inverse.Comparison.SupportCutData

/-! # Two consequences of tracial completeness used in rank comparison -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

/-- Murray–von Neumann comparison in finite factors, on finite
amplifications. The trace counts the diagonal copies without normalization.
The theorem factorComparison proves this for the intrinsic definition. -/
def FactorComparison : Prop :=
  ∀ (R : Type) [Ring R] [StarRing R] [Algebra ℂ R] (τ : R → ℂ),
    Tracial.FiniteFactor τ → Comparable τ

/-- The theorem normalSupportCuts obtains these projections by taking
trace limits of continuous functions, then restricting to a matrix corner. -/
def NormalSupportCuts : Prop :=
  ∀ (R : Type) [Ring R] [StarRing R] [Algebra ℂ R] (τ : R → ℂ),
    Tracial.FiniteFactor τ → SupportCuts τ

end BoundaryDomains.RankRing
