import Paper.Score

namespace NPOracle

private theorem total_mul {n : Nat} (f : Fin n → Nat) (w : Nat) :
    total (fun i => f i * w) = total f * w := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total_succ, total_succ f, Nat.add_mul, ih]

/-- Double counting for the exact one-batch lower bound. Integer weights
represent sign-word mass after clearing denominators. The half-mass equation
is the orthogonality condition supplied by the query-state model. -/
theorem exact_phase_count_lower {a words : Nat} (s : Fin words → Fin (a + 1) → Bool)
    (w : Fin words → Nat) (m : Nat) (hn : 0 < total w)
    (hword : ∀ u, wordChanges (s u) ≤ m)
    (half : ∀ i, 2 * phaseChangeMass s w i = total w) : (a + 1) / 2 ≤ m := by
  let edge (u : Fin words) (i : Fin a) := s u i.castSucc ≠ s u i.succ
  have he (u : Fin words) : (fun i => indicator (edge u i) (w u)) =
      fun i => indicator (edge u i) 1 * w u := by
    funext i
    by_cases h : edge u i <;> simp [indicator, h]
  have hm : total (phaseChangeMass s w) ≤ m * total w := by
    unfold phaseChangeMass
    change total (fun i => total (fun u => indicator (edge u i) (w u))) ≤ m * total w
    rw [total_swap]
    have ht (u : Fin words) : total (fun i => indicator (edge u i) (w u)) ≤ m * w u := by
      rw [he, total_mul]
      exact Nat.mul_le_mul_right _ (hword u)
    have ht' := total_le ht
    have hr : total (fun u => m * w u) = m * total w := by
      simp only [Nat.mul_comm m, total_mul]
    exact hr ▸ ht'
  have h := congrArg total (funext half)
  have ht : total (fun i => 2 * phaseChangeMass s w i) = 2 * total (phaseChangeMass s w) := by
    simp only [Nat.mul_comm 2, total_mul]
  rw [ht, total_const] at h
  have hh := Nat.mul_le_mul_left 2 hm
  rw [h, ← Nat.mul_assoc] at hh
  have hb := Nat.le_of_mul_le_mul_right hh hn
  omega

end NPOracle
