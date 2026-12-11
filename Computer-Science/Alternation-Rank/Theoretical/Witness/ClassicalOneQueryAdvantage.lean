import Theoretical.Witness.ClassicalHiddenOptimum
import Theoretical.Witness.HiddenOneQueryAdvantage

open Filter

namespace NPOracle.WitnessBatchPlan

private theorem binary_single_query_minimax {q : Nat} (hq : 0 < q) :
    let a := (2 : Nat) ^ q - 1
    minimax a (min a (balancedCapacity 1 1 - 1)) = 1 / 2 + 1 / (2 * (a : ℝ)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  let a := (2 : Nat) ^ (n + 1) - 1
  have hpow : 0 < (2 : Nat) ^ n := pow_pos (by decide) n
  have ha : 0 < a := by dsimp [a]; rw [pow_succ]; omega
  have hodd : a % 2 = 1 := by dsimp [a]; rw [pow_succ]; omega
  have hpar : (a - 1) % 2 = 0 := by omega
  have hcap : balancedCapacity 1 1 = 2 := by decide
  have hmin : min a (balancedCapacity 1 1 - 1) = 1 := by
    rw [hcap]
    exact min_eq_right ha
  change minimax a _ = 1 / 2 + 1 / (2 * (a : ℝ))
  rw [hmin, minimax, ite_eq_right ha.ne', ite_eq_left hpar]
  have hn : 2 * (a - (a - 1) / 2) = a + 1 := by omega
  have hn' : 2 * ((a - (a - 1) / 2 : Nat) : ℝ) = (a : ℝ) + 1 := by exact_mod_cast hn
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  field_simp
  linarith only [hn']

/-- The exact classical one-query abstract advantage transfers from below.
Q3b gives the matching above bound with its actual budget-dependent error. -/
theorem classical_hidden_one_query_error {q budget : Nat} (hq : 0 < q) (hb : 1 ≤ budget) :
    let a := (2 : Nat) ^ q - 1
    let score := classicalHiddenOptimum a (2 ^ (4 * q)) 1 1 budget
    1 / (2 * (a : ℝ)) ≤ score - 1 / 2 ∧
      score - 1 / 2 ≤ 1 / (2 * (a : ℝ)) + (budget : ℝ) / ((2 : ℝ) ^ q) ^ 3 := by
  let a := (2 : Nat) ^ q - 1
  let L := (2 : ℝ) ^ q
  let marks := (2 : Nat) ^ (4 * q)
  let δ := min 1 ((a : ℝ) * budget / marks)
  let score := classicalHiddenOptimum a marks 1 1 budget
  have hmarks : 0 < marks := pow_pos (by decide) _
  have hL : 0 < L := by positivity
  obtain ⟨hlo, hhi⟩ := classical_hidden_optimum_compare (a := a) (r := 1) hmarks hb
  change _ ≤ score at hlo
  change score ≤ (1 - δ) * minimax a (min a (balancedCapacity 1 1 - 1)) + δ at hhi
  rw [binary_single_query_minimax hq] at hlo hhi
  have hA : (a : ℝ) ≤ L := by
    change (((2 : Nat) ^ q - 1 : Nat) : ℝ) ≤ (2 : ℝ) ^ q
    exact_mod_cast Nat.sub_le ((2 : Nat) ^ q) 1
  have hmarks' : (marks : ℝ) = L ^ 4 := by
    dsimp [marks, L]
    rw [Nat.cast_pow, Nat.mul_comm, pow_mul]
    norm_num
  have hδ : δ ≤ (budget : ℝ) / L ^ 3 := by
    calc
      _ ≤ (a : ℝ) * budget / marks := min_le_right ..
      _ ≤ L * budget / L ^ 4 := by rw [hmarks']; gcongr
      _ = _ := by field_simp
  have hδ₀ : 0 ≤ δ := le_min (by norm_num) (by positivity)
  have hn : 0 ≤ 1 / 2 + 1 / (2 * (a : ℝ)) := by positivity
  have hupper : score ≤ 1 / 2 + 1 / (2 * (a : ℝ)) + (budget : ℝ) / L ^ 3 := by
    nlinarith only [hhi, hδ, mul_nonneg hδ₀ hn]
  exact ⟨by linarith only [hlo], by linarith only [hupper]⟩

private theorem eventually_polynomial_le_binary (d : Nat) :
    ∀ᶠ q : Nat in atTop, ((q : ℝ) + 1) ^ d ≤ (2 : ℝ) ^ q := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt d (show (1 : ℝ) < 2 by norm_num)
  have hs := h.const_mul ((2 : ℝ) ^ d)
  rw [mul_zero] at hs
  filter_upwards [eventually_ge_atTop 1, hs.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)]
    with q hq ht
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hh : ((2 * (q : ℝ)) ^ d) / (2 : ℝ) ^ q ≤ 1 := by
    rw [mul_pow]
    exact (by simpa only [mul_div_assoc] using ht.le)
  have hp : (2 * (q : ℝ)) ^ d ≤ (2 : ℝ) ^ q :=
    (div_le_iff₀ (by positivity)).mp hh |>.trans_eq (one_mul _)
  exact (pow_le_pow_left₀ (by positivity) (by linarith only [hq']) d).trans hp

/-- With polynomial actual test budgets, the genuine classical one-query
advantage is bounded between one half and twice the inverse rank count. -/
theorem classical_hidden_one_query_advantage (budget : Nat → Nat)
    (hb : ∀ q, 1 ≤ budget q)
    (hbudget : ∃ d : Nat, ∀ᶠ q : Nat in atTop, (budget q : ℝ) ≤ ((q : ℝ) + 1) ^ d) :
    ∀ᶠ q : Nat in atTop,
      let score := classicalHiddenOptimum (2 ^ q - 1) (2 ^ (4 * q)) 1 1 (budget q)
      (1 / 2 : ℝ) / (2 : ℝ) ^ q ≤ score - 1 / 2 ∧ score - 1 / 2 ≤ 2 / (2 : ℝ) ^ q := by
  obtain ⟨d, hd⟩ := hbudget
  filter_upwards [eventually_ge_atTop 1, hd, eventually_polynomial_le_binary d] with q hq hpoly hpoly'
  let a := (2 : Nat) ^ q - 1
  let L := (2 : ℝ) ^ q
  let score := classicalHiddenOptimum a (2 ^ (4 * q)) 1 1 (budget q)
  have hL : 2 ≤ L := by
    change (2 : ℝ) ≤ (2 : ℝ) ^ q
    convert pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hq using 1
    norm_num
  have hL' : 0 < L := by positivity
  have hA : (a : ℝ) = L - 1 := by
    dsimp [a, L]
    rw [Nat.cast_sub (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : Nat)) _)),
      Nat.cast_pow, Nat.cast_one]
    norm_num
  have hA' : 0 < (a : ℝ) := by linarith
  have hlo : (1 / 2 : ℝ) / L ≤ 1 / (2 * (a : ℝ)) := by
    rw [div_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hhi : (1 : ℝ) / (2 * (a : ℝ)) ≤ 1 / L :=
    one_div_le_one_div_of_le hL' (by linarith)
  have herror : (budget q : ℝ) / L ^ 3 ≤ 1 / L := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc
      _ ≤ L * L := mul_le_mul_of_nonneg_right (hpoly.trans hpoly') hL'.le
      _ ≤ L ^ 3 := by nlinarith [sq_nonneg L, mul_nonneg (sq_nonneg L) (show 0 ≤ L - 1 by linarith)]
  obtain ⟨hlow, hhigh⟩ := classical_hidden_one_query_error (Nat.lt_of_succ_le hq) (hb q)
  change (1 / 2 : ℝ) / L ≤ score - 1 / 2 ∧ score - 1 / 2 ≤ 2 / L
  refine ⟨hlo.trans hlow, hhigh.trans ?_⟩
  calc
    _ ≤ 1 / L + 1 / L := add_le_add hhi herror
    _ = _ := by ring

/-- For the same binary hidden-witness families, the ratio of the coherent
one-query advantage to the classical one-query advantage grows linearly in q. -/
theorem hidden_one_query_advantage_ratio (width : Nat → Nat → Nat)
    (r tests directBudget budget : Nat → Nat)
    (hwidth : ∀ q, QuantumQuery.positiveWidths (width q) (r q) = [1])
    (htests : ∀ q, 1 ≤ tests q) (hbudget : ∀ q, 1 ≤ budget q)
    (hquantum : ∃ d : Nat, ∀ᶠ q : Nat in atTop,
      (tests q : ℝ) ≤ ((q : ℝ) + 1) ^ d ∧ (directBudget q : ℝ) ≤ ((q : ℝ) + 1) ^ d)
    (hclassical : ∃ d : Nat, ∀ᶠ q : Nat in atTop, (budget q : ℝ) ≤ ((q : ℝ) + 1) ^ d) :
    ∃ lower upper : ℝ, 0 < lower ∧ 0 < upper ∧ ∀ᶠ q : Nat in atTop,
      let qAdv := OrderedWitness.hiddenOptimum (2 ^ q - 1) (2 ^ (4 * q)) (width q)
        (r q) (tests q) (directBudget q) - 1 / 2
      let cAdv := classicalHiddenOptimum (2 ^ q - 1) (2 ^ (4 * q)) 1 1 (budget q) - 1 / 2
      lower * (q : ℝ) ≤ qAdv / cAdv ∧ qAdv / cAdv ≤ upper * (q : ℝ) := by
  obtain ⟨l, u, hl, hu, hq⟩ :=
    OrderedWitness.hidden_one_query_weak_advantage width r tests directBudget hwidth htests hquantum
  refine ⟨l / 2, 2 * u, by positivity, by positivity, ?_⟩
  filter_upwards [hq, classical_hidden_one_query_advantage budget hbudget hclassical]
    with q hq hc
  let L := (2 : ℝ) ^ q
  let qAdv := OrderedWitness.hiddenOptimum (2 ^ q - 1) (2 ^ (4 * q)) (width q)
    (r q) (tests q) (directBudget q) - 1 / 2
  let cAdv := classicalHiddenOptimum (2 ^ q - 1) (2 ^ (4 * q)) 1 1 (budget q) - 1 / 2
  change l * ((q : ℝ) / L) ≤ qAdv ∧ qAdv ≤ u * ((q : ℝ) / L) at hq
  change (1 / 2 : ℝ) / L ≤ cAdv ∧ cAdv ≤ 2 / L at hc
  have hpos : 0 < cAdv := (show 0 < (1 / 2 : ℝ) / L by positivity).trans_le hc.1
  change l / 2 * (q : ℝ) ≤ qAdv / cAdv ∧ qAdv / cAdv ≤ 2 * u * (q : ℝ)
  constructor
  · apply (le_div_iff₀ hpos).mpr
    calc
      _ ≤ (l / 2 * (q : ℝ)) * (2 / L) := mul_le_mul_of_nonneg_left hc.2 (by positivity)
      _ = l * ((q : ℝ) / L) := by ring
      _ ≤ _ := hq.1
  · apply (div_le_iff₀ hpos).mpr
    calc
      _ ≤ u * ((q : ℝ) / L) := hq.2
      _ = (2 * u * (q : ℝ)) * ((1 / 2 : ℝ) / L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc.1 (by positivity)

end NPOracle.WitnessBatchPlan
