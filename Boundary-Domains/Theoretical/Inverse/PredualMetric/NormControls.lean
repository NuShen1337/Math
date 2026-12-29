import Theoretical.Inverse.PredualMetric.TraceState
import Statement.Inverse.SpectralCuts.ContinuousCuts

/-! # Comparison of the trace norm after multiplication by a contraction -/

noncomputable section
namespace BoundaryDomains.Tracial

open Filter Topology TopologicalSpace
open scoped Classical

variable {R E : Type} [CStarAlgebra R] [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {τ : R →ₗ[ℂ] ℂ} {X Y : R}

open scoped CStarAlgebra
variable [PartialOrder R] [StarOrderedRing R]

theorem TracePairing.ball (P : TracePairing τ E) (hx : ‖X‖ ≤ 1) :
    InBall τ X := by
  have hn : ‖star X*X‖ ≤ 1 := by
    rw [CStarRing.norm_star_mul_self]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hx
  have h : 0 ≤ 1-star X*X := sub_nonneg.mpr
    ((CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg X)).mp hn)
  intro Y
  have hu := P.nonneg (CFC.sqrt (1-star X*X)*Y)
  rw [squareTwo,star_mul,(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (1-star X*X))).star_eq,
    mul_assoc,← mul_assoc (CFC.sqrt _),CFC.sqrt_mul_sqrt_self _ h,sub_mul,one_mul,
    mul_sub,map_sub,Complex.sub_re,sub_nonneg] at hu
  rw [squareTwo,squareTwo,star_mul]
  simpa only [mul_assoc] using hu

theorem TracePairing.upper (P : TracePairing τ E) (X : R) :
    ‖P.represent X‖ ≤ Real.sqrt (squareTwo τ X) := by
  obtain ⟨Y,hy,he⟩ := P.norming X
  have hu := P.norm_trace (Y*X)
  rw [P.cyclic Y,he,Complex.norm_real,Real.norm_eq_abs,abs_norm] at hu
  exact hu.trans (Real.sqrt_le_sqrt (P.ball hy X))

end BoundaryDomains.Tracial
