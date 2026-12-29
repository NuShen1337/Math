import Statement.Inverse.Amplification.MatrixTrace
import Theoretical.Inverse.TraceConvergence.TraceProducts

/-! # Linearity, normalization and cyclicity of the matrix trace -/

noncomputable section
namespace BoundaryDomains.Tracial

open scoped Classical

open Finset Matrix

theorem matrixTrace_re {R : Type} (τ : R → ℂ) (K : Type) [Fintype K]
    (X : Matrix K K R) :
    (matrixTrace τ K X).re = (Fintype.card K : ℝ)⁻¹ * RankRing.mtrace τ X := by
  rw [matrixTrace,RankRing.mtrace,← Complex.ofReal_natCast,← Complex.ofReal_inv]
  simp [Complex.mul_re,Complex.re_sum]

theorem matrixTrace_scalar {R : Type} [Ring R] {K : Type} [Fintype K] [Nonempty K] (τ : R → ℂ) (a : R) :
    matrixTrace τ K (Matrix.scalar K a) = τ a := by
  simp [matrixTrace,Matrix.scalar_apply,nsmul_eq_mul]

variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}
  {K : Type} [Fintype K]

theorem FiniteFactor.sum_trace (F : FiniteFactor τ) {I : Type} (s : Finset I)
    (z : I → R) : τ (∑ i ∈ s, z i) = ∑ i ∈ s, τ (z i) := by
  induction s using Finset.induction_on with
  | empty =>
    have h := F.normalized 0
    simpa using h
  | @insert i s h ih => rw [sum_insert h,sum_insert h,F.additive,ih]

theorem FiniteFactor.matrix_add (F : FiniteFactor τ) (X Y : Matrix K K R) :
    matrixTrace τ K (X+Y) = matrixTrace τ K X + matrixTrace τ K Y := by
  simp only [matrixTrace,Matrix.add_apply,F.additive,sum_add_distrib,mul_add]

theorem FiniteFactor.matrix_linear (F : FiniteFactor τ) (z : ℂ) (X : Matrix K K R) :
    matrixTrace τ K (z • X) = z * matrixTrace τ K X := by
  simp only [matrixTrace,Matrix.smul_apply,F.linear,← Finset.mul_sum]
  exact mul_left_comm _ _ _

theorem FiniteFactor.matrix_star (F : FiniteFactor τ) (X : Matrix K K R) :
    matrixTrace τ K (star X) = star (matrixTrace τ K X) := by
  rw [matrixTrace,matrixTrace,star_mul,star_inv₀,star_natCast,star_sum]
  rw [mul_comm]
  simp only [Matrix.star_eq_conjTranspose,conjTranspose_apply,F.adjoint]

theorem FiniteFactor.matrix_cyclic (F : FiniteFactor τ) (X Y : Matrix K K R) :
    matrixTrace τ K (X*Y) = matrixTrace τ K (Y*X) := by
  simp only [matrixTrace,Matrix.mul_apply,F.sum_trace]
  rw [Finset.sum_comm]
  exact congrArg (_ * ·) (sum_congr rfl fun i _ =>
    sum_congr rfl fun j _ => F.cyclic (X j i) (Y i j))

theorem FiniteFactor.matrix_normalized [Nonempty K] (F : FiniteFactor τ) (z : ℂ) :
    matrixTrace τ K (algebraMap ℂ (Matrix K K R) z) = z := by
  change matrixTrace τ K (Matrix.scalar K (algebraMap ℂ R z)) = z
  rw [matrixTrace_scalar,F.normalized]

end BoundaryDomains.Tracial
