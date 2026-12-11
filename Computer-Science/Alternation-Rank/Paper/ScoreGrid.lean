import Paper.ScoreGap
import Mathlib.Tactic.FieldSimp

namespace NPOracle.ScoreGrid

/-- Subtracting one before division realizes ceiling minus one exactly. -/
def threshold (k j : Nat) : Nat := ((2*k+1)^j - 1) / (2*k)^j

theorem le_threshold {k j t : Nat} (hk : 0 < k) :
    t ≤ threshold k j ↔ t * (2*k)^j < (2*k+1)^j := by
  unfold threshold
  rw [Nat.le_div_iff_mul_le (by positivity)]
  have : 0 < (2*k+1)^j := by positivity
  omega

theorem threshold_eq {k : Nat} (hk : 0 < k) (j : Nat) :
    (threshold k j : ℤ) = (Nat.ceil ((1 + (1 / (k : ℝ)) / 2) ^ j) : ℤ) - 1 := by
  have h (t : Nat) : t ≤ threshold k j ↔
      t + 1 ≤ Nat.ceil ((1 + (1 / (k : ℝ)) / 2) ^ j) := by
    have eq : 1 + (1 / (k : ℝ)) / 2 = (2*k+1 : ℝ) / (2*k) := by
      field_simp

    rw [le_threshold hk, Nat.add_one_le_ceil_iff, eq, div_pow,
      lt_div_iff₀ (by positivity)]
    norm_cast
  have lo := (h _).mp le_rfl
  have hi := mt (h (threshold k j + 1)).mpr (Nat.not_succ_le_self _)
  omega

/-- The bad score is encoded as one plus the maximum, or zero if absent.
The scaled gap is the relative gap condition with delta equal to 1/k. -/
theorem separator {k bits good bad : Nat} (hk : 0 < k) (fit : good+1 < 2^bits)
    (gap : k*bad + (good+1) ≤ k*(good+1)) :
    ∃ j : Fin (2*k*bits), bad ≤ threshold k j.val ∧ threshold k j.val ≤ good := by
  have hgap : 1 / (k : ℝ) * (good + 1) ≤ (good : ℝ) - ((bad : ℤ) - 1 : ℤ) := by
    have h : (k:ℝ)*bad + (good+1) ≤ k*(good+1) := by exact_mod_cast gap
    push_cast
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    nlinarith only [h]
  obtain ⟨j,hj,lo,hi⟩ := geometric_separator good ((bad : ℤ)-1) (1/k)
    (by positivity) hgap bits fit
  have eq : 2 / (1 / (k : ℝ)) = ((2*k : Nat) : ℝ) := by simp
  rw [eq, Nat.ceil_natCast] at hj
  rw [← threshold_eq hk] at lo hi
  exact ⟨⟨j,hj⟩,by simp only; omega,by simp only; omega⟩

theorem empty_bad {k bits good : Nat} (hk : 0 < k) (fit : good+1 < 2^bits) :
    ∃ j : Fin (2*k*bits), threshold k j.val = 0 ∧ threshold k j.val ≤ good := by
  have hb : 0 < bits := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at fit
  exact ⟨⟨0,by positivity⟩,by simp [threshold],by simp [threshold]⟩

/-- Any highest feasible grid entry separates, even if rounding creates ties.
No order on the indices or uniqueness of the maximizing execution is needed. -/
theorem highest_feasible {k bits good bad : Nat} (hk : 0 < k) (fit : good+1 < 2^bits)
    (gap : k*bad + (good+1) ≤ k*(good+1))
    (j : Fin (2*k*bits)) (feasible : threshold k j.val ≤ good)
    (highest : ∀ i : Fin (2*k*bits), threshold k i.val ≤ good →
      threshold k i.val ≤ threshold k j.val) :
    bad ≤ threshold k j.val ∧ threshold k j.val ≤ good := by
  obtain ⟨i,lo,hi⟩ := separator hk fit gap
  exact ⟨lo.trans (highest i hi), feasible⟩

end NPOracle.ScoreGrid

