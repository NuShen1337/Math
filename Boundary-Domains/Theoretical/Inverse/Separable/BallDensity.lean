import Theoretical.Inverse.Separable.SourceInBall
import Theoretical.Inverse.Separable.SubsequenceDensity

/-! # Separability in the intrinsic trace metric -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {R : Type} [Ring R] [StarRing R] {τ : R → ℂ}
  {X Y Z : R} {x y z : ℝ} {S : Set R}

variable [Algebra ℂ R] [StarModule ℂ R] {B : StarSubalgebra ℂ R}

theorem separable_subset (F : FiniteFactor τ) (H : TraceCore τ S)
    (hb : ∀ X : R, X ∈ B ↔ Nearby τ S X) :
    TwoSeparable (fun Z : B => τ Z.val) := by
  let P := {X : R | X ∈ B ∧ InBall τ X}
  have h₀ : (0:R) ∈ P := by
    refine ⟨B.zero_mem,fun Y => ?_⟩
    rw [zero_mul,(F.faithful 0).mpr rfl]
    exact F.nonneg _
  obtain ⟨T,ht,he⟩ := ball_net F S H.small P h₀ (fun X hx => (hb X).mp hx.1)
  exact ⟨fun n => ⟨T n,(ht n).1⟩,fun n => (ball_agrees F H hb _).mpr (ht n).2,
    fun Y hy => he Y.val ⟨Y.property,(ball_agrees F H hb _).mp hy⟩⟩

end BoundaryDomains.Tracial
