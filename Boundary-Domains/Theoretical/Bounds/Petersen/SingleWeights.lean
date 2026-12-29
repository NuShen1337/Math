import Statement.Bounds.Petersen.Pairs

/-! # A finite integer Gram identity for twice the identity plus Petersen adjacency -/

noncomputable section
namespace BoundaryDomains.Bounds.Petersen

open Finset

theorem increasing : ∀ i, pick i 0 < pick i 1 := by
  decide

theorem distinct_pairs : ∀ i j, pick i 0 = pick j 0 → pick i 1 = pick j 1 → i = j := by
  decide

theorem all_pairs : ∀ a b : Fin 5, a < b → ∃ i, pick i 0 = a ∧ pick i 1 = b := by
  decide

theorem diagonal (i : Fin 10) : single i i = 2 := by
  simp [single]

theorem separate {i j : Fin 10} (hne : i ≠ j) :
    0 < single i j ↔ ∀ a b, pick i a ≠ pick j b := by
  rw [single,ite_eq_right hne]
  split
  · next h => exact iff_of_true (by decide) h
  · next h => exact iff_of_false (by decide) h

theorem row_sum : ∀ i, ∑ j, single i j = 5 := by
  decide

theorem integer_gram : ∀ i j, ∑ u, feature i u * feature j u = 12 * (single i j : ℤ) := by
  decide

theorem single_gram (i j : Fin 10) :
    ∑ u, (feature i u : ℝ) * (feature j u : ℝ) = 12 * (single i j : ℝ) := by
  exact_mod_cast integer_gram i j

end BoundaryDomains.Bounds.Petersen
