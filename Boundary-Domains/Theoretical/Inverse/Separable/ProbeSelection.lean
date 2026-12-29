import Statement.Inverse.Separable.NearData

/-! # One bounded witness for each rational strict inequality -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {R : Type} [Ring R] [StarRing R] {τ : R → ℂ}
  {X Y Z : R} {x y z : ℝ} {S : Set R}

theorem select_probes (τ : R → ℂ) :
    ∃ W : Witnesses R, ∀ X b (q : ℚ), (∃ Y, InBall τ Y ∧ (q:ℝ) < excess τ b X Y) →
      InBall τ (W X b q) ∧ (q:ℝ) < excess τ b X (W X b q) := by
  have h (X : R) (b : Bool) (q : ℚ) :
      ∃ Z, (∃ Y, InBall τ Y ∧ (q:ℝ) < excess τ b X Y) →
        InBall τ Z ∧ (q:ℝ) < excess τ b X Z := by
    by_cases ht : ∃ Y, InBall τ Y ∧ (q:ℝ) < excess τ b X Y
    · obtain ⟨Z,hz⟩ := ht
      exact ⟨Z,fun _ => hz⟩
    · exact ⟨0,fun he => (ht he).elim⟩
  choose W hw using h
  exact ⟨W,hw⟩

end BoundaryDomains.Tracial
