import Theoretical.Inverse.PredualMetric.PositiveExcess

/-! # Agreement of the intrinsic tracial ball and the operator unit ball -/

noncomputable section
namespace BoundaryDomains.Tracial

open Filter Topology TopologicalSpace
open scoped Classical

variable {R E : Type} [CStarAlgebra R] [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {τ : R →ₗ[ℂ] ℂ} {X Y : R}

open scoped CStarAlgebra
variable [PartialOrder R] [StarOrderedRing R]

theorem TracePairing.ball_iff (P : TracePairing τ E) (X : R) :
    ‖X‖ ≤ 1 ↔ InBall τ X := by
  refine ⟨P.ball,?_⟩
  intro h
  let A := star X * X
  let Y := aboveCut A 0
  have ha : 0 ≤ A := star_mul_self_nonneg _
  have hy : 0 ≤ Y := aboveCut_nonneg A _
  have hh : (τ (A*Y)).re ≤ (τ Y).re := P.contracts_positive h hy
  have hs : squareTwo τ Y = 0 := by
    apply le_antisymm _ (P.nonneg _)
    rw [squareTwo,(IsSelfAdjoint.of_nonneg hy).star_eq,show Y=aboveCut A 0 from rfl,
      ← excess_squared ha,map_sub,Complex.sub_re,sub_nonpos]
    exact hh
  have hz : aboveCut A 0 = 0 := P.faithful Y hs
  have he := aboveCut_residual ha 0
  rw [hz,sub_zero,show A = star X * X from rfl,CStarRing.norm_star_mul_self,
    show cutLevel 0 = 1 by norm_num [cutLevel]] at he
  nlinarith [norm_nonneg X]

end BoundaryDomains.Tracial
