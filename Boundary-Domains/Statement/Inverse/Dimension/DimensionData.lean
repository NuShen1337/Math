import Statement.Inverse.Comparison.SupportTests
import Mathlib.Algebra.Star.StarProjection

/-! # Dimension from a tracial functional and right supports -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}

/-- Rank calculations use only comparison and equality of the traces
of the right and left supports. A matrix algebra has discrete trace range. -/
structure Scale (R : Type) [Ring R] [StarRing R] where
  tr : R →+ ℝ
  unit : tr 1 = 1
  pos : ∀ P, IsStarProjection P → 0 ≤ tr P
  cyclic : ∀ A B, tr (A*B) = tr (B*A)
  faithful : ∀ A, tr (star A*A) = 0 → A = 0
  rs : R → R
  proj : ∀ A, IsStarProjection (rs A)
  fixed : ∀ A, A * rs A = A
  kills : ∀ A B, A*B = 0 → rs A * B = 0
  balance : ∀ A, tr (rs (star A)) = tr (rs A)
  compare : ∀ P Q, IsStarProjection P → IsStarProjection Q → tr P ≤ tr Q →
    ∃ U, star U * U = P ∧ Q * U = U

def Scale.rk (D : Scale R) (A : R) : ℝ := D.tr (D.rs A)

end BoundaryDomains.Free
