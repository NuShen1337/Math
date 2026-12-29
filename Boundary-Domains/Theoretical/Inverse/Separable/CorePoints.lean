import Statement.Inverse.Separable.NearData
import Theoretical.Inverse.TraceMetric.ProbeBounds

/-! # The trace closure is stable under sums and involution -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {R : Type} [Ring R] [StarRing R] {τ : R → ℂ}
  {X Y Z : R} {x y z : ℝ} {S : Set R}

variable [Algebra ℂ R]

theorem nearby_self (F : FiniteFactor τ) (hx : X ∈ S) : Nearby τ S X := by
  exact fun ε h => ⟨X,hx,by rwa [sub_self,(F.length_zero _).mpr rfl]⟩

theorem nearby_add (F : FiniteFactor τ) (H : TraceCore τ S)
    (hx : Nearby τ S X) (hy : Nearby τ S Y) : Nearby τ S (X+Y) := by
  intro ε hε
  obtain ⟨A,ha,he⟩ := hx _ (half_pos hε)
  obtain ⟨B,hb,hf⟩ := hy _ (half_pos hε)
  refine ⟨A+B,H.add _ ha _ hb,?_⟩
  rw [show X+Y-(A+B) = X-A+(Y-B) by abel]
  exact (F.length_add _ _).trans_lt (by linarith)

theorem nearby_star (F : FiniteFactor τ) (H : TraceCore τ S)
    (hx : Nearby τ S X) : Nearby τ S (star X) := by
  intro ε hε
  obtain ⟨A,ha,he⟩ := hx _ hε
  exact ⟨star A,H.adj _ ha,by rwa [← star_sub,F.length_star]⟩

end BoundaryDomains.Tracial
