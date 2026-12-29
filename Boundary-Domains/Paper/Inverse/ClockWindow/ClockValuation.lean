import Statement.Inverse.Realization.JointData
import Paper.Inverse.Ancestors.ValuationObstruction
import Theoretical.Inverse.PowerLaw.LevelRates
import Theoretical.Inverse.Neutral.ClockLower

/-! # A zero price forces the two-adic depth of the order -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock
open scoped Classical

variable {V J W U : Type} [Fintype V] [Fintype W] [Fintype U] [Fintype J]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k Q : ℕ}

theorem clock_depth (L : Curve) (hd : 0 < d) (ht : 0 ≤ t)
    (h : price .complex (neutral L.p L.q) d t = 0) :
    (L.c*L.floorCoeff/20)*L.depthCost (d.factorization 2) ≤ t := by
  obtain ⟨X,hX,hh⟩ := (no_charge _ ht hd).mp h
  obtain ⟨hr,hr'⟩ := positive_defect (hX 0).1
  obtain ⟨hs,hs'⟩ := positive_defect (hX 1).1
  have hv := L.valuation_obstruction hd hr hr' hs hs' _ (residual_bound hX hh)
  let k := d.factorization 2
  change L.stepAt k / (10*((k:ℝ)+1)) ≤ 2*t at hv
  rw [div_le_iff₀ (by positivity)] at hv
  rw [L.depth_eq]
  change L.c*L.floorCoeff/20 * (L.costScale k/(1+k)) ≤ t
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith [(L.step_rates k).1]

end BoundaryDomains.Joint
