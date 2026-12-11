import Paper.Score

namespace NPOracle

private theorem suffix_bound {n : Nat} (w : Fin n → Nat)
    (h : ∀ i, w i ≤ 1 + total (fun j => if i < j then w j else 0)) :
    total w < 2^n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have tail := ih (fun i => w i.succ) (by
      intro i
      have hi := h i.succ
      rw [total_succ] at hi
      simpa using hi)
    have head := h 0
    rw [total_succ] at head
    simp at head
    rw [total_succ,Nat.pow_succ]
    omega

theorem weight_width {n : Nat} {G : SignedDAG n} {w : Fin n → Nat}
    (hw : WeightEquation G w) : total w < 2^n := by
  apply suffix_bound
  intro i
  rw [hw i]
  apply Nat.add_le_add_left
  apply total_le
  intro j
  by_cases h : Derived G i j
  · have lt : i < j := derived_lt h
    rw [indicator_true h,ite_eq_left lt]
    exact Nat.le_refl _
  · rw [indicator_false h]
    exact Nat.zero_le _

theorem score_width {n : Nat} (G : SignedDAG n) (x : Transcript n) :
    score (pathWeight G) x < 2^n :=
  Nat.lt_of_le_of_lt (score_le_weight _ _) (weight_width (pathWeight_equation G))

end NPOracle
