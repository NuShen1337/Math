import Statement.Bounds.Weights.CompleteWeights
import Theoretical.Bounds.Weights.WeightedPorts

/-! # The weighted parameters of the complete port system -/

noncomputable section
namespace BoundaryDomains.Bounds.Weighted

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {k r m : ℕ} {K : Type} [RCLike K] {C D κ ξ : ℝ}

theorem whole_gram (k : ℕ) : (whole k).PosSemidef := by
  let U : Block ℝ k 1 := Matrix.of fun _ _ => 1
  have h : whole k = U * Uᴴ := by ext; simp [whole,U,Matrix.mul_apply]
  rw [h]
  exact Matrix.posSemidef_self_mul_conjTranspose U

theorem whole_parameters (k : ℕ) :
    (∀ i, ∑ j, whole k i j = (k:ℝ)) ∧ (whole k).trace = k ∧
      ∀ i j : Fin k, (allPorts i j:ℝ) = whole k i j - (if i = j then whole k i i else 0) := by
  refine ⟨by simp [whole],by simp [whole,trace],?_⟩
  intro i j
  by_cases h : i = j <;> simp [allPorts,h,whole]

theorem complete_copies (i : Fin k) :
    copies allPorts i = (univ.erase i).sigma (fun _ => {0}) ∧
      (copies allPorts i).card = k-1 := by
  have h : copies allPorts i = (univ.erase i).sigma (fun _ => {0}) := by
    ext ⟨j,t⟩
    by_cases he : i = j
    · subst j
      simp [copies,allPorts]
    · simp [copies,allPorts,he,Ne.symm he]
  refine ⟨h,?_⟩
  rw [h]
  simp

end BoundaryDomains.Bounds.Weighted
