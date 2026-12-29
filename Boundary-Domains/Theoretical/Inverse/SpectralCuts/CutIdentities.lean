import Theoretical.Inverse.SpectralCuts.CutFunctions
import Theoretical.Inverse.SpectralCuts.TraceOrder

/-! # Continuous inverse and monotone approximate identity -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

open scoped CStarAlgebra

variable {R : Type} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] {τ : R → ℂ} {A B : R} {m n : ℕ}

theorem cutInverse_right (ha : 0 ≤ A) (n : ℕ) : cutInverse A n * A = softCut A n := by
  unfold cutInverse softCut softAt
  rw [cfc_mul (invAt n) (fun x => x) A (invAt_continuous n).continuousOn
    continuous_id.continuousOn,cfc_id' ℝ A (IsSelfAdjoint.of_nonneg ha)]

theorem cutInverse_left (ha : 0 ≤ A) (n : ℕ) : A * cutInverse A n = softCut A n := by
  have h : star (cutInverse A n) = cutInverse A n := IsSelfAdjoint.cfc
  have h' : star (softCut A n) = softCut A n := IsSelfAdjoint.cfc
  simpa only [star_mul,h,h',(IsSelfAdjoint.of_nonneg ha).star_eq] using
    congrArg star (cutInverse_right ha n)

theorem softCut_nonneg (ha : 0 ≤ A) (n : ℕ) : 0 ≤ softCut A n :=
  cfc_nonneg fun _ hx => softAt_nonneg n (spectrum_nonneg_of_nonneg ha hx)

theorem softCut_le (A : R) (n : ℕ) : softCut A n ≤ 1 :=
  cfc_le_one _ _ fun x _ => softAt_le_one n x

theorem softCut_mono (ha : 0 ≤ A) : Monotone (softCut A) := by
  intro i j hij
  exact (cfc_le_iff _ _ A (softAt_continuous i).continuousOn
    (softAt_continuous j).continuousOn (IsSelfAdjoint.of_nonneg ha)).mpr
    fun _ hx => softAt_mono (spectrum_nonneg_of_nonneg ha hx) hij

theorem aboveCut_nonneg (A : R) (n : ℕ) : 0 ≤ aboveCut A n :=
  cfc_nonneg fun _ _ => le_max_right _ _

omit [PartialOrder R] [StarOrderedRing R] in
theorem aboveCut_fixed (A : R) (n : ℕ) : aboveCut A n * softCut A n = aboveCut A n := by
  unfold aboveCut softCut
  rw [← cfc_mul _ _ _ (aboveAt_continuous n).continuousOn (softAt_continuous n).continuousOn]
  exact cfc_congr fun x _ => aboveAt_fixed n x

end BoundaryDomains.Tracial
