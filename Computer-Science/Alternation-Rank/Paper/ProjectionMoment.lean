import Complexitylib.Classes.Randomized.Hashing
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith

open Complexity

namespace NPOracle.ProjectionBucket

variable {n m s : ℕ}

/-- Cauchy-Schwarz on the seeds with positive cell size. -/
theorem mean_sq_le_prob_mul_second (h : PairwiseIndependentHash n m s)
    (S : Finset (BitString n)) (t : BitString m) :
    h.averageCellSize S t ^ 2 ≤
      eventProb (h.nonemptyCellEvent S t) * h.averageCellSizeSquare S t := by
  have hc := sq_sum_le_card_mul_sum_sq (s := h.nonemptyCellEvent S t)
    (f := fun z => (h.cellSize S t z : ℚ))
  have hsum : (∑ z ∈ h.nonemptyCellEvent S t, (h.cellSize S t z : ℚ)) =
      ∑ z, (h.cellSize S t z : ℚ) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro z _ hz
    simpa [PairwiseIndependentHash.nonemptyCellEvent] using hz
  rw [hsum] at hc
  unfold PairwiseIndependentHash.averageCellSize eventProb PairwiseIndependentHash.averageCellSizeSquare
  rw [div_pow, div_mul_div_comm, ← sq]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact hc.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _))
    (Nat.cast_nonneg _))

/-- The second moment gives a nontrivial bound even below mean one. -/
theorem mean_div_one_add_le_prob (h : PairwiseIndependentHash n m s)
    (S : Finset (BitString n)) (t : BitString m) :
    let a := (S.card : ℚ) / 2 ^ m
    a / (1 + a) ≤ eventProb (h.nonemptyCellEvent S t) := by
  let a := (S.card : ℚ) / 2 ^ m
  have ha : 0 ≤ a := by unfold a; positivity
  have hp := eventProb_nonneg (h.nonemptyCellEvent S t)
  have h2 : h.averageCellSizeSquare S t ≤ a + a ^ 2 := by
    unfold a
    rw [h.averageCellSizeSquare_eq, div_pow, Nat.mul_comm 2 m, pow_mul]
    apply add_le_add_right
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [sq, ← Nat.cast_mul]
    exact Nat.cast_le.mpr (Nat.sub_le _ _)
  have hc := (mean_sq_le_prob_mul_second h S t).trans (mul_le_mul_of_nonneg_left h2 hp)
  rw [h.averageCellSize_eq] at hc
  change a ^ 2 ≤ _ at hc
  change a / (1 + a) ≤ _
  rcases ha.eq_or_lt with he | he
  · simpa [← he] using hp
  apply (div_le_iff₀ (by positivity : 0 < 1 + a)).mpr
  apply le_of_mul_le_mul_left _ he
  nlinarith only [hc]

end NPOracle.ProjectionBucket
