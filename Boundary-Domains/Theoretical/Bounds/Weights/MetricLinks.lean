import Statement.Bounds.Sparse.PortData

/-! # Sizes of the cliques and matched pairs in the metric example -/

noncomputable section
namespace BoundaryDomains.Bounds.Sparse

open Matrix Simplex Finset
open scoped Matrix Matrix.Norms.L2Operator

variable {k p d m r : ℕ} {K : Type} [RCLike K] {Φ γ ε : ℝ}
  {T : Fin k → Finset (Fin k × Fin k)} {a b : Fin k × Fin k}

theorem port_count (k : ℕ) : (off k).card = k*(k-1) := by
  simp [off,Finset.offDiag_card,Nat.mul_sub]

theorem metric_count (k p : ℕ) : (metricLabels k p).card = 2*p*k*(k-1) := by
  rw [metricLabels,card_product,port_count]
  simp only [card_univ,Labels,Fintype.card_sum,Fintype.card_fin]
  ring

theorem hard_size (ha : a ∈ off k) (p : ℕ) : (hardGroup a p).card = 4*p := by
  have hn : a.1 ≠ a.2 := by simpa [off] using ha
  have he : a ≠ a.swap := fun h => hn (congrArg Prod.fst h)
  rw [hardGroup,card_product,card_pair he]
  simp only [card_univ,Labels,Fintype.card_sum,Fintype.card_fin]
  ring

theorem hard_same {i : Labels p} (h : (b,i) ∈ hardGroup a p) : hardGroup b p = hardGroup a p := by
  have hh : b=a ∨ b=a.swap := by simpa [hardGroup] using h
  rcases hh with rfl|rfl
  · rfl
  · simp [hardGroup,Finset.pair_comm]

theorem metric_degree (h : (neighbors T a).card ≤ 21) (i : Labels p) :
    (metricLinks T a i).card ≤ 44*p-1 := by
  rw [metricLinks,card_erase_of_mem (by simp),card_product,card_univ]
  apply Nat.sub_le_sub_right
  simp only [Labels,Fintype.card_sum,Fintype.card_fin]
  have hi : (insert a (neighbors T a)).card ≤ 22 :=
    (card_insert_le _ _).trans (by omega)
  exact (Nat.mul_le_mul_right (p+p) hi).trans_eq (by ring)

end BoundaryDomains.Bounds.Sparse
