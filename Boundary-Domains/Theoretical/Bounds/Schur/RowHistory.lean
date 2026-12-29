import Theoretical.Bounds.Schur.StageUpdate

/-! # Recording the nonzero pivots in the order in which they occur -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix Finset
open scoped Matrix ComplexOrder
variable {V : Type} {M : Data V} {k i j : V}

theorem sweep_append (M : Data V) (xs ys : List V) :
    sweep M (xs ++ ys) = sweep (sweep M xs) ys := by
  simp [sweep,List.foldl_append]

theorem record_first (M : Data V) (s xs : List V) :
    (xs.foldl record (M,s)).1 = sweep M xs := by
  induction xs generalizing M s with
  | nil => rfl
  | cons k xs ih => exact ih (step M k) _

theorem pivots_append (M : Data V) (xs : List V) (k : V) :
    pivots M (xs ++ [k]) = if (sweep M xs).1 k k = 0 then pivots M xs else k :: pivots M xs := by
  rw [pivots,List.foldl_append,List.foldl_cons,List.foldl_nil,record,record_first]
  rfl

theorem pivots_length (M : Data V) (xs : List V) :
    (pivots M xs).length ≤ xs.length := by
  induction xs using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton xs k ih =>
    rw [pivots_append,List.length_append,List.length_singleton]
    split
    · exact ih.trans (Nat.le_succ _)
    · exact Nat.succ_le_succ ih

theorem sweep_hermitian (h : (pack M).IsHermitian) (xs : List V) :
    (pack (sweep M xs)).IsHermitian := by
  induction xs generalizing M with
  | nil => exact h
  | cons k xs ih => exact ih (step_hermitian h k)

end BoundaryDomains.Bounds.Schur
