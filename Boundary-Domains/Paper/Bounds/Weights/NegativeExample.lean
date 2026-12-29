import Theoretical.Bounds.Weights.CompleteParameters
import Theoretical.Bounds.Petersen.FrameColumns
import Theoretical.Bounds.Weights.GramLower

/-! # The one-port obstruction to allowing a negative internal error -/

noncomputable section
namespace BoundaryDomains.Bounds.Weighted

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {k r m : ℕ} {K : Type} [RCLike K] {C D κ ξ : ℝ}

theorem one_copy (i : Fin 2) :
    ((copies allPorts i).card = 1) ∧ Poincare (copies allPorts i) ∅ C := by
  have hc : (copies allPorts i).card = 1 := by rw [(complete_copies i).2]
  refine ⟨hc,?_⟩
  obtain ⟨a,h⟩ := Finset.card_eq_one.mp hc
  rw [h]
  intro f
  simp

theorem negative_budget (K : Type) [RCLike K] (hr : 0 < r) (hc : 0 < C) (hd : 0 < D)
    (hl : -(1/(6*C*D)) < κ) (hn : κ < 0) :
    (whole 2).PosSemidef ∧
    (∀ i : Fin 2, (copies allPorts i).card = 1 ∧ Poincare (copies allPorts i) ∅ C ∧
      2*((∅ : Finset (CopyIndex 2 × CopyIndex 2)).card:ℝ) ≤ ((copies allPorts i).card:ℝ)*D) ∧
    (∃ P : Fin 2 → CopyIndex 2 → Block K (2*r) (2*r),
      (∀ i a, IsProjection (P i a) ∧ (P i a).rank = r) ∧
      (∀ i, ∀ e ∈ (∅ : Finset (CopyIndex 2 × CopyIndex 2)),
        energy (P i e.1-P i e.2) ≤ (r:ℝ)*κ) ∧
      (∀ i j l, l < allPorts i j → pair (P i ⟨j,l⟩) (P j ⟨i,l⟩) = 0)) ∧
    2*(r:ℝ) < (r:ℝ)*2*2/((whole 2).trace + (2*2-(whole 2).trace)*(6*(C*D*κ)+3*0)) := by
  refine ⟨whole_gram _,?_,?_,?_⟩
  · intro i
    exact ⟨(one_copy i (C := C)).1,(one_copy i).2,by simp; positivity⟩
  · obtain ⟨F,hf,he⟩ := Petersen.standard_frames K 2 r
    refine ⟨fun i _ => F i * (F i)ᴴ,fun i _ => frame_projection (hf i),by simp,?_⟩
    intro i j l h
    have hv : i ≠ j := by intro heq; simp [allPorts,heq] at h
    rw [frame_overlap (hf i),he i j hv]
    simp [energy,pair]
  · rw [(whole_parameters 2).2.1]
    norm_num
    have hp : 0 < 6*C*D := by positivity
    rw [← neg_div,div_lt_iff₀ hp] at hl
    have ha : 6*C*D*κ < 0 := mul_neg_of_pos_of_neg hp hn
    rw [lt_div_iff₀ (by linarith)]
    nlinarith [mul_neg_of_pos_of_neg (show 0 < (r:ℝ) by positivity) ha]

/-- On singleton rows the scalar inequality alone places no sign
restriction on C. With C = -1/12 and D = κ = 1, the proposed lower bound
is 4r on data realized in dimension 2r. -/
theorem negative_constant (K : Type) [RCLike K] (hr : 0 < r) :
    (whole 2).PosSemidef ∧
    (∀ i : Fin 2, (copies allPorts i).card = 1 ∧
      Poincare (copies allPorts i) ∅ (-1/12) ∧
      ∀ x ∈ copies allPorts i,
        (((∅ : Finset (CopyIndex 2 × CopyIndex 2)).filter fun e =>
          e.1 = x ∨ e.2 = x).card : ℝ) ≤ 1) ∧
    (∃ P : Fin 2 → Block K (2*r) (2*r),
      (∀ i, IsProjection (P i) ∧ (P i).rank = r) ∧
      (∀ i j, i ≠ j → RCLike.re (P i * P j).trace = 0)) ∧
    (r:ℝ)*2*2/((whole 2).trace + (2*2-(whole 2).trace)*(6*((-1/12)*1*1)+3*0)) =
      4*r ∧ 2*(r:ℝ) < 4*r := by
  refine ⟨whole_gram _, ?_, ?_, ?_, by linarith [show 0 < (r:ℝ) by positivity]⟩
  · intro i
    exact ⟨(one_copy (C := (-1/12)) i).1, (one_copy i).2, by simp⟩
  · obtain ⟨F,hf,he⟩ := Petersen.standard_frames K 2 r
    refine ⟨fun i => F i * (F i)ᴴ, fun i => frame_projection (hf i), ?_⟩
    intro i j hij
    have h := frame_overlap (hf i) (F j)
    rw [he i j hij, pair, (frame_projection (hf i)).1.hermitian] at h
    simpa [energy, pair] using h
  · rw [(whole_parameters 2).2.1]
    ring

end BoundaryDomains.Bounds.Weighted
