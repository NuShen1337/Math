import Theoretical.Inverse.SpectralCuts.GramCuts

/-! # Positive parts of evenly spaced translates -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

open scoped CStarAlgebra

variable {R : Type} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] {τ : R → ℂ} {A B P Q X Y V W : R} {m n : ℕ}

def ramp (b δ : ℝ) (i : ℕ) (x : ℝ) := max (x+b-i*δ) 0

theorem ramp_continuous (b δ : ℝ) (i : ℕ) : Continuous (ramp b δ i) := by
  unfold ramp
  fun_prop

theorem step_ramp (b δ : ℝ) (hδ : 0 ≤ δ) (i : ℕ) (x : ℝ) :
    let u := ramp b δ i x
    let v := ramp b δ (i+1) x
    0 ≤ u-v ∧ u-v ≤ δ ∧ v*(u-v-δ) = 0 := by
  simp only [ramp,Nat.cast_add,Nat.cast_one]
  rcases le_total (x+b-i*δ) 0 with h|h
  · rw [max_eq_right h,max_eq_right (show x+b-(i+1:ℝ)*δ ≤ 0 by linarith)]
    simp [hδ]
  rw [max_eq_left h]
  rcases le_total (x+b-(i+1:ℝ)*δ) 0 with g|g
  · rw [max_eq_right g,sub_zero,zero_mul]
    exact ⟨h,by linarith,rfl⟩
  rw [max_eq_left g,show x+b-(i:ℝ)*δ-(x+b-(i+1:ℝ)*δ) = δ by ring]
  simp [hδ]

variable {δ : ℝ}

def rampCut (A : R) (δ : ℝ) (i : ℕ) := cfc (ramp ‖A‖ δ i) A

theorem rampCut_pos (A : R) (δ : ℝ) (i : ℕ) : 0 ≤ rampCut A δ i :=
  cfc_nonneg fun _ _ => le_max_right _ _

omit [PartialOrder R] [StarOrderedRing R] in
theorem rampCut_first [Nontrivial R] (h : IsSelfAdjoint A) (δ : ℝ) :
    rampCut A δ 0 = A + ‖A‖ • (1:R) := by
  have hh : rampCut A δ 0 = cfc (fun x : ℝ => x + ‖A‖) A := by
    apply cfc_congr
    intro x hx
    have ht := _root_.spectrum.norm_le_norm_of_mem hx
    rw [Real.norm_eq_abs] at ht
    simp only [ramp,Nat.cast_zero,zero_mul,sub_zero]
    exact max_eq_left (by linarith [(abs_le.mp ht).1])
  rw [hh,cfc_add _ (fun x : ℝ => x) (fun _ => ‖A‖),cfc_id' ℝ A h,cfc_const _ A h,
    Algebra.algebraMap_eq_smul_one]

omit [PartialOrder R] [StarOrderedRing R] in
theorem rampCut_last [Nontrivial R] (hb : 2 * ‖A‖ ≤ n * δ) :
    rampCut A δ n = 0 := by
  have he : rampCut A δ n = cfc (fun _ : ℝ => 0) A := by
    apply cfc_congr
    intro x hx
    have ht := _root_.spectrum.norm_le_norm_of_mem hx
    rw [Real.norm_eq_abs] at ht
    exact max_eq_right (by linarith [(abs_le.mp ht).2])
  exact he.trans (cfc_zero ℝ A)

end BoundaryDomains.Tracial
