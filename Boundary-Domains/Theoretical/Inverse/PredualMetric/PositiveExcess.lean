import Theoretical.Inverse.PredualMetric.NormControls
import Theoretical.Inverse.SpectralCuts.CutErrors

/-! # The excess above one detects elements outside the operator unit ball -/

noncomputable section
namespace BoundaryDomains.Tracial

open Filter Topology TopologicalSpace
open scoped Classical

variable {R E : Type} [CStarAlgebra R] [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {τ : R →ₗ[ℂ] ℂ} {X Y : R}

open scoped CStarAlgebra
variable [PartialOrder R] [StarOrderedRing R]

theorem excess_squared (hx : 0 ≤ X) :
    X*aboveCut X 0 - aboveCut X 0 = aboveCut X 0 * aboveCut X 0 := by
  have hs := IsSelfAdjoint.of_nonneg hx
  have hp := (aboveAt_continuous 0).continuousOn (s := _root_.spectrum ℝ X)
  have hi := (continuous_id' : Continuous fun x : ℝ => x).continuousOn (s := _root_.spectrum ℝ X)
  have he : cfc (fun t => t * aboveAt 0 t - aboveAt 0 t) X =
      cfc (fun t => aboveAt 0 t * aboveAt 0 t) X := by
    apply cfc_congr
    intro t _
    have h : cutLevel 0 = 1 := by norm_num [cutLevel]
    simp only [aboveAt,h]
    rcases le_total t 1 with ht|ht
    · rw [max_eq_right (sub_nonpos.mpr ht)]
      ring
    rw [max_eq_left (sub_nonneg.mpr ht)]
    ring
  rw [cfc_sub (fun t => t*aboveAt 0 t) _ _ (hi.mul hp) hp,
    cfc_mul (fun t => t) _ _ hi hp,cfc_id' ℝ X hs,cfc_mul _ _ _ hp hp] at he
  exact he

theorem TracePairing.contracts_positive (P : TracePairing τ E) (h : InBall τ X)
    (hy : 0 ≤ Y) : (τ (star X * X * Y)).re ≤ (τ Y).re := by
  have hp := h (CFC.sqrt Y)
  have hs := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg Y)).star_eq
  rw [squareTwo,squareTwo,star_mul,hs,mul_assoc,P.cyclic,
    mul_assoc,mul_assoc X,CFC.sqrt_mul_sqrt_self Y hy] at hp
  simpa only [mul_assoc,CFC.sqrt_mul_sqrt_self Y hy] using hp

end BoundaryDomains.Tracial
