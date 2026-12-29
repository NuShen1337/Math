import Theoretical.Inverse.TraceMetric.TraceExpansions

/-! # Scalar estimates and positivity of the trace norm -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {R : Type} [Ring R] [StarRing R] {τ : R → ℂ}
  {X Y Z : R} {x y z : ℝ} {S : Set R}

variable [Algebra ℂ R]

theorem FiniteFactor.star_scale (F : FiniteFactor τ) (a : ℂ) (X : R) :
    star (a • X) = (star a) • star X := by
  rw [Algebra.smul_def,star_mul,F.scalarStar,Algebra.smul_def,Algebra.commutes]

theorem FiniteFactor.qscale (F : FiniteFactor τ) (a : ℂ) (X : R) :
    squareTwo τ (a • X) = ‖a‖^2 * squareTwo τ X := by
  rw [squareTwo,F.star_scale,smul_mul_assoc,mul_smul_comm,F.linear,F.linear,← mul_assoc,
    Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  simp [squareTwo]

theorem FiniteFactor.pair_scale (F : FiniteFactor τ) (a : ℝ) (X Y : R) :
    pairing τ ((a:ℂ) • X) Y = a * pairing τ X Y := by
  rw [pairing,F.star_scale,smul_mul_assoc,F.linear]
  simp [pairing]

theorem FiniteFactor.length_sq (F : FiniteFactor τ) (X : R) :
    lengthTwo τ X ^ 2 = squareTwo τ X := by
  exact Real.sq_sqrt (F.nonneg _)

theorem FiniteFactor.length_zero (F : FiniteFactor τ) (X : R) :
    lengthTwo τ X = 0 ↔ X = 0 := by
  rw [lengthTwo,Real.sqrt_eq_zero (F.nonneg _),F.faithful]

omit [Algebra ℂ R] in
theorem nonneg_length (τ : R → ℂ) (X : R) : 0 ≤ lengthTwo τ X := by
  exact Real.sqrt_nonneg _

end BoundaryDomains.Tracial
