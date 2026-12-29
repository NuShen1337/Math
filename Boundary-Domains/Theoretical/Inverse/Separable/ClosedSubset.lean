import Statement.Inverse.Separable.NearData
import Theoretical.Inverse.TraceMetric.ProbeBounds

/-! # Closure under limits for the squared trace distance -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {R : Type} [Ring R] [StarRing R] {τ : R → ℂ}
  {X Y Z : R} {x y z : ℝ} {S : Set R}

variable [Algebra ℂ R]

theorem nearby_closed (F : FiniteFactor τ) {A : ℕ → R}
    (ha : ∀ n, Nearby τ S (A n))
    (he : Tendsto (fun n => squareTwo τ (A n-X)) atTop (𝓝 0)) : Nearby τ S X := by
  intro ε hε
  have h : Tendsto (fun n => lengthTwo τ (A n-X)) atTop (𝓝 0) := by
    simpa only [lengthTwo,Real.sqrt_zero] using he.sqrt
  obtain ⟨n,hn⟩ := (h.eventually_lt_const (half_pos hε)).exists
  obtain ⟨Y,hy,hh⟩ := ha n _ (half_pos hε)
  refine ⟨Y,hy,(F.through _ (A n) _).trans_lt ?_⟩
  rw [F.length_diff X (A n)]
  exact (add_lt_add hn hh).trans_eq (add_halves ε)

end BoundaryDomains.Tracial
