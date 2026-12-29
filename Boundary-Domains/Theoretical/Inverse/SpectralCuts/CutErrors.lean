import Theoretical.Inverse.SpectralCuts.CutIdentities

/-! # The part lost at a threshold has norm at most that threshold -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

open scoped CStarAlgebra

variable {R : Type} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] {τ : R → ℂ} {A B : R} {m n : ℕ}

theorem softCut_residual (ha : 0 ≤ A) (n : ℕ) :
    ‖A - A * softCut A n‖ ≤ cutLevel n := by
  have hs := (IsSelfAdjoint.of_nonneg ha)
  have hp := (softAt_continuous n).continuousOn (s := _root_.spectrum ℝ A)
  have hid := (continuous_id' : Continuous fun x : ℝ => x).continuousOn (s := _root_.spectrum ℝ A)
  have hl : ‖cfc (fun x => x - x * softAt n x) A‖ ≤ cutLevel n :=
    norm_cfc_le (cutLevel_pos n).le fun _ hx => softAt_residual n (spectrum_nonneg_of_nonneg ha hx)
  rwa [cfc_sub _ (fun x => x * softAt n x) _ hid (hid.mul hp),cfc_mul _ _ _ hid hp,cfc_id' ℝ A hs] at hl

theorem aboveCut_residual (ha : 0 ≤ A) (n : ℕ) :
    ‖A - aboveCut A n‖ ≤ cutLevel n := by
  have hid := (continuous_id' : Continuous fun x : ℝ => x).continuousOn (s := _root_.spectrum ℝ A)
  have hl : ‖cfc (fun x => x - aboveAt n x) A‖ ≤ cutLevel n :=
    norm_cfc_le (cutLevel_pos n).le fun _ hx => aboveAt_residual n (spectrum_nonneg_of_nonneg ha hx)
  rwa [cfc_sub _ _ _ hid (aboveAt_continuous n).continuousOn,
    cfc_id' ℝ A (IsSelfAdjoint.of_nonneg ha)] at hl

end BoundaryDomains.Tracial
