import Theoretical.Inverse.TraceMetric.TracePair

/-! # Cauchy–Schwarz from positivity of a real linear combination -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {R : Type} [Ring R] [StarRing R] {τ : R → ℂ}
  {X Y Z : R} {x y z : ℝ} {S : Set R}

variable [Algebra ℂ R]

theorem FiniteFactor.qreal (F : FiniteFactor τ) (a : ℝ) (X : R) :
    squareTwo τ ((a:ℂ) • X) = a^2 * squareTwo τ X := by
  rw [F.qscale,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem FiniteFactor.pair_bound (F : FiniteFactor τ) (X Y : R) :
    pairing τ X Y ≤ lengthTwo τ X * lengthTwo τ Y := by
  have hz : τ 0 = 0 := by simpa using F.normalized 0
  by_cases hx : lengthTwo τ X = 0
  · rw [hx,(F.length_zero X).mp hx]
    simp [pairing,hz]
  by_cases hy : lengthTwo τ Y = 0
  · rw [hy,(F.length_zero Y).mp hy]
    simp [pairing,hz]
  have hp := lt_of_le_of_ne (nonneg_length τ X) (Ne.symm hx)
  have hq := lt_of_le_of_ne (nonneg_length τ Y) (Ne.symm hy)
  have h := F.nonneg (((lengthTwo τ Y:ℂ) • X)-((lengthTwo τ X:ℂ) • Y))
  rw [F.qsub,F.qreal,F.qreal,F.pair_scale,F.cross X,F.pair_scale,F.cross Y,
    ← F.length_sq X,← F.length_sq Y] at h
  apply le_of_mul_le_mul_left _ (show 0 < 2 * lengthTwo τ X * lengthTwo τ Y by positivity)
  linarith only [h]

end BoundaryDomains.Tracial
