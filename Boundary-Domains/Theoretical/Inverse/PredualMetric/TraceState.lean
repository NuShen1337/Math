import Theoretical.Inverse.PredualMetric.PairingRange

/-! # Variance and the trace bound in the two norm -/

noncomputable section
namespace BoundaryDomains.Tracial

open Filter Topology TopologicalSpace
open scoped Classical

variable {R E : Type} [CStarAlgebra R] [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {τ : R →ₗ[ℂ] ℂ} {X Y : R}

theorem TracePairing.variance (P : TracePairing τ E) (X : R) :
    ‖τ X‖^2 ≤ squareTwo τ X := by
  have h := P.nonneg (X - (τ X) • (1:R))
  rw [squareTwo,star_sub,star_smul,star_one,sub_mul,mul_sub,mul_sub,
    mul_smul_comm,mul_one,smul_mul_assoc,one_mul,smul_mul_assoc,one_mul,
    map_sub,map_sub,map_sub,map_smul,map_smul,map_smul,map_smul,P.adjoint,P.normalized,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_one,Complex.star_def,mul_comm (τ X),
    Complex.conj_mul',Complex.sub_re,Complex.sub_re,Complex.sub_re,
    ← Complex.ofReal_pow,Complex.ofReal_re] at h
  unfold squareTwo
  linarith

theorem TracePairing.norm_trace (P : TracePairing τ E) (X : R) :
    ‖τ X‖ ≤ Real.sqrt (squareTwo τ X) := by
  exact Real.le_sqrt_of_sq_le (P.variance X)

theorem TracePairing.lower (P : TracePairing τ E) (X : R) :
    squareTwo τ X ≤ ‖X‖*‖P.represent X‖ := by
  rw [squareTwo,P.cyclic]
  exact (Complex.re_le_norm _).trans ((P.dual_bound _ _).trans_eq (by rw [norm_star]))

end BoundaryDomains.Tracial
