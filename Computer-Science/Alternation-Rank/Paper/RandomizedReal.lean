import Paper.RandomizedMonotone
import Theoretical.Witness.WitnessProbability
import Theoretical.Machines.Core.FiniteSums
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace NPOracle

section Word

variable {T : Type} [Fintype T] {a K : Nat}

private noncomputable def good (w : Fin (a + 1) → Bool) (i : Fin (a + 1)) : ℝ :=
  (indicator (w i = parityLabel i) 1 : Nat)

private noncomputable def flip (w : Fin (a + 1) → Bool) (i : Fin a) : ℝ :=
  (indicator (w i.castSucc ≠ w i.succ) 1 : Nat)

private theorem good_adjacent (w : Fin (a + 1) → Bool) (i : Fin a) :
    good w i.castSucc + good w i.succ ≤ 1 + flip w i := by
  have hnonneg : 0 ≤ flip w i := Nat.cast_nonneg _
  by_cases h₁ : w i.castSucc = parityLabel i.castSucc
  · by_cases h₂ : w i.succ = parityLabel i.succ
    · have hf : w i.castSucc ≠ w i.succ := by
        rw [h₁, h₂]
        exact parity_label_flips i
      unfold good flip
      rw [indicator_true h₁, indicator_true h₂, indicator_true hf]
      norm_num
    · simp only [good, indicator_true h₁, indicator_false h₂, Nat.cast_one, Nat.cast_zero, add_zero]
      linarith only [hnonneg]
  · by_cases h₂ : w i.succ = parityLabel i.succ
    · simp only [good, indicator_false h₁, indicator_true h₂, Nat.cast_one, Nat.cast_zero, zero_add]
      linarith only [hnonneg]
    · simp only [good, indicator_false h₁, indicator_false h₂, Nat.cast_zero, zero_add]
      linarith only [hnonneg]

private theorem weighted_edge_bound (p : T → ℝ) (hp : ∀ t, 0 ≤ p t) (hn : ∑ t, p t = 1)
    (w : T → Fin (a + 1) → Bool) (hK : ∀ t, wordChanges (w t) ≤ K)
    (v : ℝ) (hv : ∀ i, v ≤ ∑ t, p t * good (w t) i) :
    (a : ℝ) * (2 * v) ≤ a + K := by
  have hpoint (i : Fin a) : 2 * v ≤ 1 + ∑ t, p t * flip (w t) i := by
    calc
      _ ≤ (∑ t, p t * good (w t) i.castSucc) + ∑ t, p t * good (w t) i.succ := by
        rw [two_mul]
        exact add_le_add (hv _) (hv _)
      _ = ∑ t, p t * (good (w t) i.castSucc + good (w t) i.succ) := by
        simp only [mul_add, Finset.sum_add_distrib]
      _ ≤ ∑ t, p t * (1 + flip (w t) i) := Finset.sum_le_sum
        fun t _ => mul_le_mul_of_nonneg_left (good_adjacent (w t) i) (hp t)
      _ = _ := by simp [mul_add, Finset.sum_add_distrib, hn]
  calc
    _ = ∑ _ : Fin a, 2 * v := by simp
    _ ≤ ∑ i : Fin a, (1 + ∑ t, p t * flip (w t) i) := Finset.sum_le_sum (fun i _ => hpoint i)
    _ = a + ∑ t, p t * ∑ i, flip (w t) i := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ a + ∑ t, p t * K := by
      apply add_le_add (le_refl _)
      apply Finset.sum_le_sum
      intro t _
      have he : ∑ i, flip (w t) i = (wordChanges (w t) : ℝ) := by
        rw [wordChanges, total_eq_sum, Nat.cast_sum]
        rfl
      rw [he]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hK t)) (hp t)
    _ = _ := by rw [← Finset.sum_mul, hn, one_mul]

private theorem weighted_position_bound (p : T → ℝ) (hp : ∀ t, 0 ≤ p t) (hn : ∑ t, p t = 1)
    (w : T → Fin (a + 1) → Bool) (hK : ∀ t, wordChanges (w t) ≤ K)
    (v : ℝ) (hv : ∀ i, v ≤ ∑ t, p t * good (w t) i) :
    ((a + 1 : Nat) : ℝ) * v ≤ ((a + 1 - (a - K + 1) / 2 : Nat) : ℝ) := by
  calc
    _ = ∑ _ : Fin (a + 1), v := by simp
    _ ≤ ∑ i : Fin (a + 1), ∑ t, p t * good (w t) i := Finset.sum_le_sum (fun i _ => hv i)
    _ = ∑ t, p t * ∑ i, good (w t) i := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ t, p t * ((a + 1 - (a - K + 1) / 2 : Nat) : ℝ) := by
      apply Finset.sum_le_sum
      intro t _
      apply mul_le_mul_of_nonneg_left _ (hp t)
      have he : ∑ i, good (w t) i = (total fun i => indicator (w t i = parityLabel i) 1 : Nat) := by
        rw [total_eq_sum, Nat.cast_sum]
        rfl
      rw [he]
      exact_mod_cast word_correct_upper (w t) (hK t)
    _ = _ := by rw [← Finset.sum_mul, hn, one_mul]

theorem weighted_word_upper (p : T → ℝ) (hp : ∀ t, 0 ≤ p t) (hn : ∑ t, p t = 1)
    (w : T → Fin (a + 1) → Bool) (hK : ∀ t, wordChanges (w t) ≤ K)
    (v : ℝ) (hv : ∀ i, v ≤ ∑ t, p t * good (w t) i) (hKa : K ≤ a) :
    v ≤ (if a = 0 then 1
      else if (a - K) % 2 = 0 then ((a - (a - K) / 2 : Nat) : ℝ) / a
      else ((a + 1 - (a - K + 1) / 2 : Nat) : ℝ) / (a + 1)) := by
  by_cases ha : a = 0
  · rw [ite_eq_left ha]
    have h₀ := hv 0
    apply h₀.trans
    calc
      _ ≤ ∑ t, p t * 1 := Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left
        (by unfold good; by_cases h : w t 0 = parityLabel (a := a) 0 <;> simp [indicator, h]) (hp t))
      _ = 1 := by simpa using hn
  · rw [ite_eq_right ha]
    by_cases he : (a - K) % 2 = 0
    · rw [ite_eq_left he]
      apply (le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha))).mpr
      have hh := weighted_edge_bound p hp hn w hK v hv
      have hn : a + K = 2 * (a - (a - K) / 2) := by omega
      have hc : (a : ℝ) + K = 2 * ((a - (a - K) / 2 : Nat) : ℝ) := by exact_mod_cast hn
      rw [hc] at hh
      linarith only [hh]
    · rw [ite_eq_right he]
      apply (le_div_iff₀ (by positivity)).mpr
      simpa [Nat.cast_add, mul_comm] using weighted_position_bound p hp hn w hK v hv

end Word

theorem exact_real_monotone_upper {n a r m : Nat} {G : SignedDAG n} {g : Transcript n → Bool}
    {T : Type} [Fintype T] (hA : IsRank G g (topSystem n) a)
    (p : T → ℝ) (hp : ∀ t, 0 ≤ p t) (hn : ∑ t, p t = 1)
    (plans : T → SystemBatchPlan G r m)
    (v : ℝ) (hv : ∀ s, v ≤ ∑ t, p t * ((indicator ((plans t).eval s = g (run s.table)) 1 : Nat) : ℝ)) :
    let K := min a (balancedCapacity r m - 1)
    v ≤ (if a = 0 then 1
      else if (a - K) % 2 = 0 then ((a - (a - K) / 2 : Nat) : ℝ) / a
      else ((a + 1 - (a - K + 1) / 2 : Nat) : ℝ) / (a + 1)) := by
  obtain ⟨states, hchain, hlevel, _, hvalue⟩ := ordered_rank_query_maps G g hA
  let base := g (zeroTranscript n)
  let w (t : T) (i : Fin (a + 1)) := Bool.xor base ((plans t).eval (states i))
  apply weighted_word_upper p hp hn w (fun t => batch_prediction_changes (plans t) states hchain base)
    v _ (Nat.min_le_left _ _)
  intro i
  have h := hv (states i)
  have he : ∀ t, ((plans t).eval (states i) = g (run (states i).table)) ↔ w t i = parityLabel i := by
    intro t
    rw [(hvalue (states i)).2, hlevel i]
    change ((plans t).eval (states i) = Bool.xor base (parityLabel i)) ↔
      Bool.xor base ((plans t).eval (states i)) = parityLabel i
    cases base <;> cases (plans t).eval (states i) <;> cases parityLabel i <;> decide
  simpa only [good, ← he] using h

theorem uniform_monotone_attainment {n r m draws wins : Nat} {G : SignedDAG n}
    {g : Transcript n → Bool} (h : ExactMonotoneSuccess G g r m draws wins) :
    ∃ plans : Fin draws → SystemBatchPlan G r m, ∀ s,
      (∑ t, uniformPrior (Fin draws) t *
        ((indicator ((plans t).eval s = g (run s.table)) 1 : Nat) : ℝ)) = (wins : ℝ) / draws := by
  obtain ⟨plans, hplans⟩ := h.1
  refine ⟨plans, fun s => ?_⟩
  simp only [uniformPrior, Fintype.card_fin]
  rw [← Finset.mul_sum, ← Nat.cast_sum, ← total_eq_sum]
  change (draws : ℝ)⁻¹ * (planCorrect g plans s : ℝ) = _
  rw [hplans s, div_eq_mul_inv, mul_comm]

end NPOracle
