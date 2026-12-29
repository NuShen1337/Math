import Statement.Inverse.TraceMetric.TraceDistance

/-! # Quadratic identities for a faithful finite trace -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {R : Type} [Ring R] [StarRing R] {τ : R → ℂ}
  {X Y Z : R} {x y z : ℝ} {S : Set R}

variable [Algebra ℂ R]

theorem FiniteFactor.trace_sub (F : FiniteFactor τ) (X Y : R) :
    τ (X-Y) = τ X - τ Y := by
  rw [eq_sub_iff_add_eq,← F.additive,sub_add_cancel]

theorem FiniteFactor.adjoint_len (F : FiniteFactor τ) (X : R) :
    squareTwo τ (star X) = squareTwo τ X := by
  rw [squareTwo,star_star,F.cyclic]
  rfl

theorem FiniteFactor.cross (F : FiniteFactor τ) (X Y : R) :
    pairing τ X Y = pairing τ Y X := by
  have h := F.adjoint (star Y * X)
  rw [star_mul,star_star] at h
  rw [pairing,pairing,h]
  rfl

theorem FiniteFactor.qadd (F : FiniteFactor τ) (X Y : R) :
    squareTwo τ (X+Y) = squareTwo τ X + squareTwo τ Y + 2*pairing τ X Y := by
  have h := F.cross Y X
  unfold pairing at *
  simp only [squareTwo,star_add,add_mul,mul_add,F.additive,Complex.add_re]
  linarith

theorem FiniteFactor.qsub (F : FiniteFactor τ) (X Y : R) :
    squareTwo τ (X-Y) = squareTwo τ X + squareTwo τ Y - 2*pairing τ X Y := by
  have h := F.cross Y X
  unfold pairing at *
  simp only [squareTwo,star_sub,sub_mul,mul_sub,F.trace_sub,Complex.sub_re]
  linarith

end BoundaryDomains.Tracial
