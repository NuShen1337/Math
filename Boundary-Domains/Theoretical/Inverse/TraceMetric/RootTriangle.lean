import Theoretical.Inverse.TraceMetric.CrossPair

/-! # Triangle and reverse triangle for the trace length -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {R : Type} [Ring R] [StarRing R] {τ : R → ℂ}
  {X Y Z : R} {x y z : ℝ} {S : Set R}

variable [Algebra ℂ R]

theorem FiniteFactor.length_add (F : FiniteFactor τ) (X Y : R) :
    lengthTwo τ (X+Y) ≤ lengthTwo τ X + lengthTwo τ Y := by
  have h := F.pair_bound X Y
  apply le_of_sq_le_sq _ (add_nonneg (nonneg_length _ _) (nonneg_length _ _))
  rw [F.length_sq,F.qadd,add_sq,F.length_sq,F.length_sq]
  linarith

theorem FiniteFactor.length_diff (F : FiniteFactor τ) (X Y : R) :
    lengthTwo τ (X-Y) = lengthTwo τ (Y-X) := by
  unfold lengthTwo
  rw [F.qsub,F.qsub,F.cross,add_comm (squareTwo τ X)]

theorem FiniteFactor.length_neg (F : FiniteFactor τ) (X : R) :
    lengthTwo τ (-X) = lengthTwo τ X := by
  simpa using F.length_diff 0 X

theorem FiniteFactor.length_sub (F : FiniteFactor τ) (X Y : R) :
    lengthTwo τ (X-Y) ≤ lengthTwo τ X + lengthTwo τ Y := by
  rw [sub_eq_add_neg]
  exact (F.length_add _ _).trans_eq (by rw [F.length_neg])

theorem FiniteFactor.through (F : FiniteFactor τ) (X Y Z : R) :
    lengthTwo τ (X-Z) ≤ lengthTwo τ (X-Y) + lengthTwo τ (Y-Z) := by
  simpa using F.length_add (X-Y) (Y-Z)

end BoundaryDomains.Tracial
