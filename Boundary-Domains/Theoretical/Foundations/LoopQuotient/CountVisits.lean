import Statement.Foundations.LoopQuotient.FirstVisit

/-! # Each first appearance increments the count by one -/

namespace BoundaryDomains.Bounded

open scoped Classical

variable {q : ℕ → ℕ → Prop} {n i j k : ℕ}

theorem labelCount_succ (q : ℕ → ℕ → Prop) (i : ℕ) :
    labelCount q (i+1) = labelCount q i + if firstVisit q i then 1 else 0 := by
  exact Finset.sum_range_succ _ _

theorem labelCount_mono (q : ℕ → ℕ → Prop) : Monotone (labelCount q) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [labelCount_succ]
  exact Nat.le_add_right _ _

theorem firstVisit.increases (hi : firstVisit q i) (hij : i < j) :
    labelCount q i < labelCount q j := by
  have h := labelCount_mono q (show i+1 ≤ j from hij)
  rw [labelCount_succ, ite_eq_left hi] at h
  exact h

theorem firstVisit.unique (hi : firstVisit q i) (hj : firstVisit q j)
    (he : labelCount q i = labelCount q j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact ((hi.increases h).ne he).elim
  · exact h
  · exact ((hj.increases h).ne he.symm).elim

theorem firstVisit.exists_index (hk : k < labelCount q n) :
    ∃ i < n, firstVisit q i ∧ labelCount q i = k := by
  induction n with
  | zero => simp [labelCount] at hk
  | succ n ih =>
    by_cases h : k < labelCount q n
    · obtain ⟨i,hi,hf,he⟩ := ih h
      exact ⟨i, Nat.lt_succ_of_lt hi, hf, he⟩
    rw [labelCount_succ] at hk
    split at hk
    · rename_i hf
      exact ⟨n, Nat.lt_succ_self _, hf, by omega⟩
    · omega

end BoundaryDomains.Bounded
