import Paper.Score
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators

namespace NPOracle

theorem total_eq_sum {n : Nat} (f : Fin n → Nat) : total f = ∑ i, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total_succ, Fin.sum_univ_succ, ih]

end NPOracle
