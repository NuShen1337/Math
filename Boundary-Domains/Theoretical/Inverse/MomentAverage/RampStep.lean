import Theoretical.Inverse.MomentAverage.LinearRamps

/-! # Difference bounds and exact saturation on the next layer -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

open scoped CStarAlgebra

variable {R : Type} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] {τ : R → ℂ} {A B P Q X Y V W : R} {m n : ℕ}

theorem rampCut_step (h : IsSelfAdjoint A) {δ : ℝ} (hd : 0 ≤ δ) (i : ℕ) :
    let X := rampCut A δ i
    let Y := rampCut A δ (i+1)
    0 ≤ X-Y ∧ X-Y ≤ δ • (1:R) ∧ Y * (X-Y-δ • (1:R)) = 0 := by
  let u := ramp ‖A‖ δ i
  let v := ramp ‖A‖ δ (i+1)
  let f := fun x => u x - v x
  have hu : Continuous u := ramp_continuous _ _ _
  have hv : Continuous v := ramp_continuous _ _ _
  have hf : Continuous f := hu.sub hv
  have hc : Continuous (fun _ : ℝ => δ) := continuous_const
  have ht : cfc f A = rampCut A δ i - rampCut A δ (i+1) :=
    cfc_sub u v A hu.continuousOn hv.continuousOn
  have hk : cfc (fun _ : ℝ => δ) A = δ • (1:R) := by
    rw [cfc_const _ _ h,Algebra.algebraMap_eq_smul_one]
  dsimp only
  rw [← ht,← hk]
  refine ⟨cfc_nonneg (fun x _ => (step_ramp ‖A‖ δ hd i x).1),?_,?_⟩
  · exact (cfc_le_iff f _ A hf.continuousOn hc.continuousOn h).mpr
      fun x _ => (step_ramp ‖A‖ δ hd i x).2.1
  change cfc v A * _ = 0
  rw [← cfc_sub f _ A hf.continuousOn hc.continuousOn,
    ← cfc_mul v (fun x => f x - δ) A hv.continuousOn (hf.sub hc).continuousOn]
  apply Eq.trans _ (cfc_zero ℝ A)
  exact cfc_congr fun x _ => (step_ramp ‖A‖ δ hd i x).2.2

end BoundaryDomains.Tracial
