import Theoretical.Inverse.FactorComparison.ProjectionComparison

/-! # A maximal projection below a trace ceiling -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

variable {R : Type} [Ring R] [StarRing R] {τ : R → ℂ} {P Q V W : R}

variable [Algebra ℂ R]

theorem FiniteFactor.maximal_projection (F : FiniteFactor τ) {x : ℝ} (hx : 0 ≤ x) :
    ∃ P : R, IsStarProjection P ∧ (τ P).re ≤ x ∧
      ∀ Q, IsStarProjection Q → (τ Q).re ≤ x → AgreesOnPart P Q → Q = P := by
  let M := {Y : R | IsStarProjection Y ∧ (τ Y).re ≤ x}
  have hz : 0 ∈ M := by
    have h : τ 0 = 0 := by simpa using F.normalized 0
    exact ⟨.zero R,by rw [h,Complex.zero_re]; exact hx⟩
  have hc (Z : ℕ → R) (W : R) (hm : ∀ i, Z i ∈ M) (ht : LimitTwo τ Z W) : W ∈ M :=
    ⟨ht.projection F (fun i => (hm i).1),le_of_tendsto (ht.trace F)
      (Eventually.of_forall fun i => (hm i).2)⟩
  obtain ⟨P,⟨hp,ht⟩,h⟩ := F.maximal_part M hz (fun _ he => projection_partial he.1) hc
  exact ⟨P,hp,ht,fun Q hq hu => h Q ⟨hq,hu⟩⟩

end BoundaryDomains.Tracial
