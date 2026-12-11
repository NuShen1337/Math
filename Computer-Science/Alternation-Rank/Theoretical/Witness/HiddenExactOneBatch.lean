import Theoretical.Witness.HiddenWitnessCompactSchedule
import Theoretical.Quantum.OrderedBitPhase
import Mathlib.Analysis.SpecificLimits.Normed

open scoped BigOperators
open Filter

namespace NPOracle.OrderedWitness

open QuantumQuery OrderedGramSDP

private theorem insufficient_bit_batch_gap {a m : Nat} (ha : a % 2 = 1)
    {ε : ℝ} (he : 0 ≤ ε) (hhalf : ε ≤ 1 / 2)
    (hm : m < (a + 1) / 2) (h : LinearBitAchieves a (fun _ => m) 1 (1 - ε)) :
    1 / (4 * (a : ℝ) ^ 2) ≤ ε := by
  obtain ⟨B, finite, P, _, hp⟩ := h
  let _ : Fintype B := finite
  have hq := bounded_error_ordered_bit_queries P ε he hhalf hp
  have hn : 2 * ((a + 1) / 2) = a + 1 := by omega
  rw [hn, Nat.cast_add, Nat.cast_one, stoppedWidth] at hq
  simp only [Nat.zero_lt_one, ite_true] at hq
  have hm' : 2 * (m : ℝ) + 2 ≤ (a : ℝ) + 1 := by
    exact_mod_cast (show 2 * m + 2 ≤ a + 1 by omega)
  have hA : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  let S := Real.sqrt (ε * (1 - ε))
  change ((a : ℝ) + 1) * (1 - 2 * S) / 2 ≤ m at hq
  have hS : (1 : ℝ) / ((a : ℝ) + 1) ≤ S := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hq, hm']
  have hS' : 1 / (2 * (a : ℝ)) ≤ S := by
    apply le_trans _ hS
    exact one_div_le_one_div_of_le (by positivity) (by linarith only [hA])
  have hsq := pow_le_pow_left₀ (show 0 ≤ (1 : ℝ) / (2 * (a : ℝ)) by positivity) hS' 2
  change (1 / (2 * (a : ℝ))) ^ 2 ≤ Real.sqrt (ε * (1 - ε)) ^ 2 at hsq
  rw [div_pow, one_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
    Real.sq_sqrt (by apply mul_nonneg he; linarith)] at hsq
  exact hsq.trans (by nlinarith)

private theorem single_width_transfer {a m r : Nat} {width : Nat → Nat} {p : ℝ}
    (hwidth : positiveWidths width r = if m = 0 then [] else [m])
    (h : LinearBitAchieves a width r p) : LinearBitAchieves a (fun _ => m) 1 p := by
  apply linear_bit_achieves_compress_empty.mpr
  have ht : positiveWidths (fun _ => m) 1 = if m = 0 then [] else [m] := by
    by_cases hm : m = 0 <;> simp [positiveWidths, hm, List.ofFn_succ]
  rw [ht, ← hwidth]
  exact linear_bit_achieves_compress_empty.mp h

/-- The hidden-witness hybrid loss cannot close the strict single-batch
gap unless the query count reaches the exact ordered-parity threshold. -/
theorem hidden_exact_single_batch_lower {a marks r m tests directBudget : Nat}
    {width : Nat → Nat} (ha : a % 2 = 1) (hmarks : 0 < marks)
    (hwidth : positiveWidths width r = if m = 0 then [] else [m])
    (hloss : hiddenReplacementLoss marks width r tests directBudget < 1 / (4 * (a : ℝ) ^ 2))
    (h : HiddenAchieves a marks width r tests directBudget 1) :
    (a + 1) / 2 ≤ m := by
  by_contra! hm
  let loss := hiddenReplacementLoss marks width r tests directBudget
  have hε : 0 ≤ loss := by unfold loss hiddenReplacementLoss; positivity
  have hA : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have hquarter : (1 : ℝ) / (4 * (a : ℝ) ^ 2) ≤ 1 / 4 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith
  have hhalf : loss ≤ 1 / 2 := hloss.le.trans (hquarter.trans (by norm_num))
  have hbit := single_width_transfer hwidth (linear_bit_achieves_of_hidden hmarks h)
  exact (insufficient_bit_batch_gap ha hε hhalf hm hbit).not_gt hloss

private theorem single_batch_hidden_loss {marks r m tests directBudget : Nat} {width : Nat → Nat}
    (hwidth : positiveWidths width r = if m = 0 then [] else [m]) :
    hiddenReplacementLoss marks width r tests directBudget =
      2 * (Real.sqrt ((m : ℝ) * tests) + directBudget) / Real.sqrt marks := by
  let cost (k : Nat) : ℝ := 2 * Real.sqrt ((k : ℝ) * tests / marks)
  have hzero : cost 0 = 0 := by simp [cost]
  have hfilter (xs : List Nat) :
      ((xs.filter (· != 0)).map cost).sum = (xs.map cost).sum := by
    induction xs with
    | nil => rfl
    | cons k xs ih => by_cases hk : k = 0 <;> simp [hk, ih, hzero]
  have hsum : (∑ t ∈ Finset.range r, cost (width t)) = cost m := by
    rw [← Fin.sum_univ_eq_sum_range (fun t => cost (width t)) r, ← List.sum_ofFn]
    have hm : (List.ofFn fun t : Fin r => cost (width t.val)) =
        (List.ofFn fun t : Fin r => width t.val).map cost := by rw [List.map_ofFn]; rfl
    rw [hm, ← hfilter]
    change ((positiveWidths width r).map cost).sum = _
    by_cases hm : m = 0 <;> simp [hwidth, hm, hzero]
  change (∑ t ∈ Finset.range r, cost (width t)) + 2 * directBudget * Real.sqrt (1 / (marks : ℝ)) = _
  rw [hsum]
  unfold cost
  rw [Real.sqrt_div (by positivity : 0 ≤ (m : ℝ) * tests),
    Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
  ring

private theorem eventually_eightfold_small (d : Nat) :
    ∀ᶠ q : Nat in atTop, 24 * ((q : ℝ) + 1) ^ d < (2 : ℝ) ^ q := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt d (show (1 : ℝ) < 2 by norm_num)
  have hs := h.const_mul (24 * (2 : ℝ) ^ d)
  rw [mul_zero] at hs
  filter_upwards [eventually_ge_atTop 1, hs.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)]
    with q hq hb
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hp : (24 * (2 * (q : ℝ)) ^ d) / (2 : ℝ) ^ q < 1 := by
    rw [mul_pow]
    convert hb using 1
    ring
  have hh : 24 * (2 * (q : ℝ)) ^ d < (2 : ℝ) ^ q := by
    simpa only [one_mul] using (div_lt_iff₀ (show 0 < (2 : ℝ) ^ q by positivity)).mp hp
  apply hh.gt.trans_le'
  gcongr
  linarith only [hq']

/-- In the b = 8q family, polynomial branch tests and direct membership
tests per paid query cannot evade the exact exponential one-batch lower bound. -/
theorem binary_hidden_exact_single_batch_eventually (d : Nat) :
    ∀ᶠ q : Nat in atTop, ∀ (r m tests directBudget : Nat) (width : Nat → Nat),
      positiveWidths width r = (if m = 0 then [] else [m]) →
      (tests : ℝ) ≤ ((q : ℝ) + 1) ^ d →
      (directBudget : ℝ) ≤ ((m : ℝ) + 1) * ((q : ℝ) + 1) ^ d →
      HiddenAchieves (2 ^ q - 1) (2 ^ (8 * q)) width r tests directBudget 1 →
      2 ^ (q - 1) ≤ m := by
  filter_upwards [eventually_ge_atTop 1, eventually_eightfold_small d] with q hq hs
  intro r m tests directBudget width hwidth htests hdirect h
  let L := (2 : ℝ) ^ q
  let A := (2 : Nat) ^ q - 1
  let H := ((q : ℝ) + 1) ^ d
  have hL : 1 ≤ L := one_le_pow₀ (by norm_num)
  have hL' : 0 < L := by positivity
  have hH : 1 ≤ H := one_le_pow₀ (le_add_of_nonneg_left (by positivity))
  have hpow : (A + 1) / 2 = 2 ^ (q - 1) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    dsimp [A]
    have hp : 1 ≤ (2 : Nat) ^ (n + 1) := Nat.succ_le_of_lt (pow_pos (by decide) _)
    rw [Nat.sub_add_cancel hp, pow_succ]
    omega
  rw [← hpow]
  by_contra! hm
  have hAodd : A % 2 = 1 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    have hn : 0 < (2 : Nat) ^ n := pow_pos (by decide) _
    dsimp [A]
    rw [pow_succ]
    omega
  have hA : (A : ℝ) ≤ L := by
    change (((2 : Nat) ^ q - 1 : Nat) : ℝ) ≤ (2 : ℝ) ^ q
    exact_mod_cast Nat.sub_le ((2 : Nat) ^ q) 1
  have hA' : 0 < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
  have hm' : (m : ℝ) ≤ L := by
    change (m : ℝ) ≤ (2 : ℝ) ^ q
    exact_mod_cast (show m ≤ (2 : Nat) ^ q by dsimp [A] at hm; omega)
  have htest' : Real.sqrt ((m : ℝ) * tests) ≤ L * H := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ L * H := mul_le_mul hm' htests (by positivity) hL'.le
      _ ≤ (L * H) ^ 2 := by nlinarith [mul_le_mul hL hH (by norm_num : (0 : ℝ) ≤ 1) hL'.le]
  have hdirect' : (directBudget : ℝ) ≤ 2 * L * H := by
    apply hdirect.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith
  have hmarks : Real.sqrt (((2 : Nat) ^ (8 * q) : Nat) : ℝ) = L ^ 4 := by
    rw [Nat.cast_pow]
    change Real.sqrt ((2 : ℝ) ^ (8 * q)) = L ^ 4
    rw [show (2 : ℝ) ^ (8 * q) = (L ^ 4) ^ 2 by rw [← pow_mul, Nat.mul_comm 8 q, pow_mul],
      Real.sqrt_sq (by positivity)]
  have he : hiddenReplacementLoss (2 ^ (8 * q)) width r tests directBudget <
      1 / (4 * (A : ℝ) ^ 2) := by
    rw [single_batch_hidden_loss hwidth, hmarks]
    calc
      _ ≤ (6 * L * H) / L ^ 4 := div_le_div_of_nonneg_right (by linarith only [htest', hdirect']) (by positivity)
      _ < 1 / (4 * L ^ 2) := by
        apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
        have hh := mul_lt_mul_of_pos_right (show 24 * H < L from hs) (show 0 < L ^ 3 by positivity)
        nlinarith only [hh]
      _ ≤ _ := by
        apply one_div_le_one_div_of_le (by positivity)
        gcongr
  exact (hidden_exact_single_batch_lower hAodd (pow_pos (by decide) _) hwidth he h).not_gt hm

end NPOracle.OrderedWitness
