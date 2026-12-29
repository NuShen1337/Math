import Theoretical.Inverse.TraceMetric.TraceTriangle

/-! # The same contractions act on the right -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {R : Type} [Ring R] [StarRing R] {τ : R → ℂ}
  {X Y Z : R} {x y z : ℝ} {S : Set R}

variable [Algebra ℂ R]

theorem FiniteFactor.star_ball (F : FiniteFactor τ) (hx : InBall τ X) :
    InBall τ (star X) := by
  intro Y
  let Z := star X * Y
  have he : pairing τ (X*Z) Y = squareTwo τ Z := by
    rw [pairing,star_mul,mul_assoc]
    rfl
  have hp := F.nonneg (X*Z-Y)
  rw [F.qsub,he] at hp
  change squareTwo τ Z ≤ _
  linarith [hx Z]

theorem FiniteFactor.right_ball (F : FiniteFactor τ) (hy : InBall τ Y) (X : R) :
    lengthTwo τ (X*Y) ≤ lengthTwo τ X := by
  rw [← F.length_star (X*Y),star_mul,← F.length_star X]
  exact F.left_ball (F.star_ball hy) _

end BoundaryDomains.Tracial
