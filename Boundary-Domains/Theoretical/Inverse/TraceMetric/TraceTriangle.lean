import Theoretical.Inverse.TraceMetric.RootTriangle

/-! # The trace length respects scalars, the involution and left contraction -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {R : Type} [Ring R] [StarRing R] {τ : R → ℂ}
  {X Y Z : R} {x y z : ℝ} {S : Set R}

variable [Algebra ℂ R]

theorem FiniteFactor.length_scale (F : FiniteFactor τ) (a : ℂ) (X : R) :
    lengthTwo τ (a • X) = ‖a‖ * lengthTwo τ X := by
  unfold lengthTwo
  rw [F.qscale,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]

theorem FiniteFactor.length_star (F : FiniteFactor τ) (X : R) :
    lengthTwo τ (star X) = lengthTwo τ X := by
  unfold lengthTwo
  rw [F.adjoint_len]

theorem FiniteFactor.left_ball (F : FiniteFactor τ) (hx : InBall τ X) (Y : R) :
    lengthTwo τ (X*Y) ≤ lengthTwo τ Y := by
  apply le_of_sq_le_sq _ (nonneg_length _ _)
  rw [F.length_sq,F.length_sq]
  exact hx Y

theorem FiniteFactor.ball_iff (F : FiniteFactor τ) (X : R) :
    InBall τ X ↔ ∀ Y, lengthTwo τ (X*Y) ≤ lengthTwo τ Y := by
  refine ⟨F.left_ball,fun h Y => ?_⟩
  rw [← F.length_sq,← F.length_sq]
  exact pow_le_pow_left₀ (nonneg_length _ _) (h Y) _

end BoundaryDomains.Tracial
