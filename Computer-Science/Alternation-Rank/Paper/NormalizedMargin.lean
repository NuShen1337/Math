import Paper.Height
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace NPOracle

variable {n : Nat} {G : SignedDAG n}

private theorem chain_margin {s : Transcript n → ℝ} {d : ℝ}
    (hstep : ∀ a b, Drop G a b → d ≤ s a - s b)
    {k : Nat} {a b : Transcript n} (h : DropChain G k a b) :
    (k : ℝ) * d ≤ s a - s b := by
  induction h with
  | nil => simp
  | @cons k x y z hd _ ih =>
    have hxy := hstep _ _ hd
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith only [hxy, ih]

private theorem chain_strict_margin {s : Transcript n → ℝ} {d : ℝ}
    (hstep : ∀ a b, Drop G a b → d < s a - s b)
    {k : Nat} {a b : Transcript n} (h : DropChain G k a b) (hk : 0 < k) :
    (k : ℝ) * d < s a - s b := by
  cases h with
  | nil => exact (Nat.lt_irrefl 0 hk).elim
  | @cons k x y z hd ht =>
    have htail := chain_margin (fun a b hab => le_of_lt (hstep a b hab)) ht
    have hxy := hstep a y hd
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith only [hxy, htail]

theorem normalized_margin_exact (G : SignedDAG n) (w : Fin n → Nat)
    (hw : WeightEquation G w) (hn : 0 < n) :
    (∃ s : Transcript n → ℝ, (∀ a, 0 ≤ s a ∧ s a ≤ 1) ∧
      ∀ a b, Drop G a b → 1 / (total w : ℝ) ≤ s a - s b) ∧
    ∀ s : Transcript n → ℝ, (∀ a, 0 ≤ s a ∧ s a ≤ 1) →
      ∃ a b, Drop G a b ∧ s a - s b ≤ 1 / (total w : ℝ) := by
  let i : Fin n := ⟨0, hn⟩
  have hwpos : 0 < total w := Nat.lt_of_lt_of_le (weight_pos hw i) (term_le_total w i)
  have hpos : (0 : ℝ) < (total w : ℝ) := by exact_mod_cast hwpos
  constructor
  · let s : Transcript n → ℝ := fun a => (score w a : ℝ) / (total w : ℝ)
    refine ⟨s, ?_, ?_⟩
    · intro a
      refine ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hpos), (div_le_one hpos).mpr ?_⟩
      exact_mod_cast score_le_weight w a
    · intro a b h
      have hnat := drop_decreases hw h
      have hcast : (score w b : ℝ) + 1 ≤ (score w a : ℝ) := by exact_mod_cast hnat
      change 1 / (total w : ℝ) ≤ (score w a : ℝ) / (total w : ℝ) -
        (score w b : ℝ) / (total w : ℝ)
      rw [← sub_div]
      exact (div_le_div_iff_of_pos_right hpos).mpr (by linarith)
  · intro s hs
    by_contra hnone
    have hstep (a b : Transcript n) (hd : Drop G a b) :
        1 / (total w : ℝ) < s a - s b := by
      exact lt_of_not_ge (fun h => hnone ⟨a, b, hd, h⟩)
    have hchain := chain_strict_margin hstep (tight_chain hw) hwpos
    rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hpos)] at hchain
    have ha := (hs (fun _ => true)).2
    have hb := (hs (fun _ => false)).1
    linarith only [hchain, ha, hb]

end NPOracle
