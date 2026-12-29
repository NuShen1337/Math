import Theoretical.Inverse.TraceMetric.BoundedMultiplier

/-! # Uniform continuity of the two tests on the unit ball -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {R : Type} [Ring R] [StarRing R] {τ : R → ℂ}
  {X Y Z : R} {x y z : ℝ} {S : Set R}

variable [Algebra ℂ R]

theorem FiniteFactor.trial_diff (F : FiniteFactor τ) (b : Bool) (X Z : R)
    (hy : InBall τ Y) :
    lengthTwo τ (trialLeft b X Y-trialLeft b Z Y) ≤ 2*lengthTwo τ (X-Z) := by
  cases b
  · have he : trialLeft false X Y - trialLeft false Z Y = (X-Z)*Y-Y*(X-Z) := by
      simp only [trialLeft,Bool.false_eq_true,↓reduceIte,sub_mul,mul_sub]
      abel
    rw [he,two_mul]
    exact (F.length_sub _ _).trans (add_le_add (F.right_ball hy _) (F.left_ball hy _))
  · simp only [trialLeft,↓reduceIte,← sub_mul]
    exact (F.right_ball hy _).trans (by linarith [nonneg_length τ (X-Z)])

theorem FiniteFactor.test_change (F : FiniteFactor τ) (b : Bool) (X Z : R)
    (hy : InBall τ Y) :
    excess τ b X Y ≤ excess τ b Z Y + 2*lengthTwo τ (X-Z) := by
  have h := F.length_add (trialLeft b X Y-trialLeft b Z Y) (trialLeft b Z Y)
  rw [sub_add_cancel] at h
  unfold excess
  linarith [F.trial_diff b X Z hy]

end BoundaryDomains.Tracial
