import Theoretical.Inverse.AmplifiedCorners.BlockCoordinates

/-! # The coordinate inclusions and the sum of compressed blocks -/

noncomputable section
namespace BoundaryDomains.Tracial.Blocks

open Matrix Finset Filter Topology Program
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {k n : ℕ}

theorem slot_entry (i j : Fin k) (a b : Fin n) :
    slot i n (finProdFinEquiv (j,a)) b =
      if j = i then (if a = b then 1 else 0) else 0 := by
  simp [slot,ite_and]

theorem slot_isometry (i : Fin k) (n : ℕ) :
    (slot i n)ᴴ * slot i n = 1 := by
  ext a b
  rw [Matrix.mul_apply,← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
  simp [slot_entry,Matrix.one_apply,eq_comm]

theorem slot_norm (i : Fin k) (n : ℕ) : ‖slot i n‖ ≤ 1 := by
  have h : ‖(1 : Square n)‖ ≤ 1 := by
    by_cases e : n = 0
    · subst n
      rw [Subsingleton.elim (1 : Square 0) 0,norm_zero]
      exact zero_le_one
    · let _ : NeZero n := ⟨e⟩
      exact norm_one.le
  rw [← slot_isometry i n,l2_opNorm_conjTranspose_mul_self] at h
  nlinarith

theorem block_expansion (X : Panel k) (n : ℕ) :
    atSize k n X = ∑ i, ∑ j, slot i n * (X i j).val n * (slot j n)ᴴ := by
  ext r s
  obtain ⟨⟨i,a⟩,rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨j,b⟩,rfl⟩ := finProdFinEquiv.surjective s
  simp [atSize_entry,Matrix.sum_apply,Matrix.mul_apply,slot_entry,apply_ite (starRingEnd ℂ)]

end BoundaryDomains.Tracial.Blocks
