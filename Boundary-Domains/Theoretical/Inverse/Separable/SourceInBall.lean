import Theoretical.Inverse.Separable.BallExtension

/-! # The two operator balls agree on the trace closure -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {R : Type} [Ring R] [StarRing R] {τ : R → ℂ}
  {X Y Z : R} {x y z : ℝ} {S : Set R}

variable [Algebra ℂ R] [StarModule ℂ R] {B : StarSubalgebra ℂ R}

theorem ball_agrees (F : FiniteFactor τ) (H : TraceCore τ S)
    (hb : ∀ X : R, X ∈ B ↔ Nearby τ S X) (X : B) :
    InBall (fun Z : B => τ Z.val) X ↔ InBall τ X.val := by
  constructor
  · intro h
    apply transfer_ball F H ((hb _).mp X.property)
    intro A ha
    exact h ⟨A,(hb _).mpr (nearby_self F ha)⟩
  · exact fun h Y => h Y.val

end BoundaryDomains.Tracial
