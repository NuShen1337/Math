import Paper.Inverse.FiniteTrace.TraceBounds

/-! # Operator bounds for multiplication in the GNS representation -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V J I : Type} {w : Ultrafilter ℕ} {d k m n : ℕ}
  {A B C : SeqMat} {x y z : ℝ}

theorem left_lift (w : Ultrafilter ℕ) (A : SeqMat) (hc : ∀ n, ‖A.val n‖ ≤ x)
    (Y : Product w) : squareTwo (tau w) (quotient w A * Y) ≤ x^2 * squareTwo (tau w) Y := by
  obtain ⟨B,rfl⟩ := quotient_onto _ Y
  rw [← map_mul]
  refine le_of_tendsto_of_tendsto' (energy_limit w (A*B)) ((energy_limit w B).const_mul _) ?_
  intro n
  exact (hs_left (A.val n) (B.val n)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc n) _) (hs_nonneg _))

theorem left_bounded (w : Ultrafilter ℕ) (X : Product w) :
    ∃ C : ℝ, ∀ Y, squareTwo (tau w) (X*Y) ≤ C * squareTwo (tau w) Y := by
  obtain ⟨A,rfl⟩ := quotient_onto _ X
  obtain ⟨c,hc⟩ := bounded_norm A
  exact ⟨c^2,left_lift w A hc⟩

theorem right_bounded (w : Ultrafilter ℕ) (Y : Product w) :
    ∃ C : ℝ, ∀ X, squareTwo (tau w) (X*Y) ≤ C * squareTwo (tau w) X := by
  obtain ⟨c,hc⟩ := left_bounded w (star Y)
  refine ⟨c,fun X => ?_⟩
  simpa only [← star_mul,square_adjoint] using hc (star X)

end BoundaryDomains.Tracial
