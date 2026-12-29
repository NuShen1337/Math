import Theoretical.Inverse.Separable.CorePoints

/-! # Detecting ball membership and centrality on the core -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {R : Type} [Ring R] [StarRing R] {τ : R → ℂ}
  {X Y Z : R} {x y z : ℝ} {S : Set R}

variable [Algebra ℂ R]

theorem test_transfer (F : FiniteFactor τ) (H : TraceCore τ S)
    (hx : Nearby τ S X) (b : Bool)
    (ht : ∀ Z ∈ S, InBall τ Z → excess τ b X Z ≤ 0)
    (Y : R) (hy : InBall τ Y) : excess τ b X Y ≤ 0 := by
  by_contra! h
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (half_pos h)
  obtain ⟨A,ha,he⟩ := hx ((q:ℝ)/4) (by positivity)
  have hu : (q:ℝ) < excess τ b A Y := by linarith [F.test_change b X A hy]
  obtain ⟨Z,hz,hz',hv⟩ := H.test A ha b q ⟨Y,hy,hu⟩
  have hh := F.test_change b A X hz'
  rw [F.length_diff A X] at hh
  linarith [ht Z hz hz']

end BoundaryDomains.Tracial
