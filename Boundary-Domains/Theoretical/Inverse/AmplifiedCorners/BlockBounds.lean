import Theoretical.Inverse.AmplifiedCorners.BlockSelector

/-! # Uniform operator bounds and extension off the chosen orders -/

noncomputable section
namespace BoundaryDomains.Tracial.Blocks

open Matrix Finset Filter Topology Program
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {k n : ℕ}

theorem atSize_bounded (X : Panel k) :
    ∃ c : ℝ, ∀ n, ‖atSize k n X‖ ≤ c := by
  choose c hc using fun i j => (X i j).property
  refine ⟨∑ i, ∑ j, c i j,fun n => ?_⟩
  rw [block_expansion]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  apply (l2_opNorm_mul _ _).trans
  rw [l2_opNorm_conjTranspose]
  apply (mul_le_of_le_one_right (norm_nonneg _) (slot_norm j n)).trans
  exact (l2_opNorm_mul _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (slot_norm i n)).trans (hc i j n))

theorem lift_blocks (hk : 0 < k) (X : Panel k) :
    ∃ A : SeqMat, ∀ n, A.val (k*n) = atSize k n X := by
  obtain ⟨c,hc⟩ := atSize_bounded X
  have h₀ : 0 ≤ c := (norm_nonneg _).trans (hc 0)
  have h (m : ℕ) :
      ∃ A : Square m, ‖A‖ ≤ c ∧ ∀ n, ∀ e : m = k*n, e ▸ A = atSize k n X := by
    by_cases e : ∃ n, m = k*n
    · obtain ⟨n,rfl⟩ := e
      refine ⟨_,hc n,fun r h => ?_⟩
      obtain rfl := Nat.eq_of_mul_eq_mul_left hk h
      rfl
    · exact ⟨0,by simpa using h₀,fun r h => (e ⟨r,h⟩).elim⟩
  choose A ha hA using h
  exact ⟨⟨A,c,ha⟩,fun n => hA _ n rfl⟩

end BoundaryDomains.Tracial.Blocks
