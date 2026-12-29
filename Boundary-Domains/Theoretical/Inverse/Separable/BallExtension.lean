import Theoretical.Inverse.Separable.TestLaw

/-! # Testing all multipliers inside the ambient algebra -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {R : Type} [Ring R] [StarRing R] {τ : R → ℂ}
  {X Y Z : R} {x y z : ℝ} {S : Set R}

variable [Algebra ℂ R]

theorem transfer_ball (F : FiniteFactor τ) (H : TraceCore τ S)
    (hx : Nearby τ S X) (ht : ∀ Z ∈ S, squareTwo τ (X*Z) ≤ squareTwo τ Z) :
    InBall τ X := by
  apply (F.ball_iff X).mpr
  intro Y
  obtain ⟨c,hc,hy⟩ := F.rescale Y
  have h (Z : R) (hz : Z ∈ S) (_ : InBall τ Z) : excess τ true X Z ≤ 0 := by
    exact sub_nonpos.mpr (Real.sqrt_le_sqrt (ht Z hz))
  have he := test_transfer F H hx true h _ hy
  change lengthTwo τ (X*(c • Y)) - lengthTwo τ (c • Y) ≤ 0 at he
  rw [mul_smul_comm,F.length_scale,F.length_scale] at he
  exact le_of_mul_le_mul_left (sub_nonpos.mp he) (norm_pos_iff.mpr hc)

end BoundaryDomains.Tracial
