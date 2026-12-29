import Theoretical.Inverse.Separable.SourceInBall
import Theoretical.Inverse.Separable.ClosedSubset

/-! # Completeness of the induced operator ball -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {R : Type} [Ring R] [StarRing R] {τ : R → ℂ}
  {X Y Z : R} {x y z : ℝ} {S : Set R}

variable [Algebra ℂ R] [StarModule ℂ R] {B : StarSubalgebra ℂ R}

theorem complete_subset (F : FiniteFactor τ) (H : TraceCore τ S)
    (hb : ∀ X : R, X ∈ B ↔ Nearby τ S X) :
    TwoComplete (fun Z : B => τ Z.val) := by
  intro A ha hc
  obtain ⟨X,hx,he⟩ := F.complete (fun n => (A n).val)
    (fun n => (ball_agrees F H hb _).mp (ha n)) hc
  have hm := nearby_closed (S:=S) F (A:=fun n => (A n).val)
    (fun n => (hb _).mp (A n).property) he
  exact ⟨⟨X,(hb _).mpr hm⟩,(ball_agrees F H hb _).mpr hx,he⟩

end BoundaryDomains.Tracial
