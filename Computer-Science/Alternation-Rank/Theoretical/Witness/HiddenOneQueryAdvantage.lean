import Theoretical.Witness.HiddenWitnessCompactSchedule
import Theoretical.Quantum.OrderedSpectrumOptimum
import Mathlib.Analysis.SpecificLimits.Normed

open scoped BigOperators
open Filter

namespace NPOracle.OrderedWitness

open QuantumQuery OrderedGramSDP PhaseGram

private theorem binary_rank_parameters {q : Nat} (hq : 0 < q) :
    0 < (2 : Nat) ^ q - 1 ∧ retainedRank ((2 : Nat) ^ q - 1) = (2 : Nat) ^ q - 1 ∧
      (((2 : Nat) ^ q - 1 : Nat) : ℝ) + 1 = (2 : ℝ) ^ q := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  have hpow : 0 < (2 : Nat) ^ n := by positivity
  have hsize : 1 ≤ (2 : Nat) ^ (n + 1) := Nat.succ_le_of_lt (by positivity)
  have hpos : 0 < (2 : Nat) ^ (n + 1) - 1 := by rw [pow_succ]; omega
  refine ⟨hpos, ?_, ?_⟩
  · have hodd : ((2 : Nat) ^ (n + 1) - 1) % 2 = 1 := by rw [pow_succ]; omega
    simp [retainedRank, hodd]
  · rw [Nat.cast_sub hsize, Nat.cast_pow, Nat.cast_one]
    norm_num

private theorem one_query_loss_eq (q : Nat) {width : Nat → Nat} {r tests directBudget : Nat}
    (hw : positiveWidths width r = [1]) :
    hiddenReplacementLoss (2 ^ (4 * q)) width r tests directBudget =
      2 * (Real.sqrt tests + directBudget) / ((2 : ℝ) ^ q) ^ 2 := by
  let marks := (2 : Nat) ^ (4 * q)
  let cost (k : Nat) : ℝ := 2 * Real.sqrt ((k : ℝ) * tests / (marks : ℝ))
  have hzero : cost 0 = 0 := by simp [cost]
  have hfilter (xs : List Nat) :
      ((xs.filter (· != 0)).map cost).sum = (xs.map cost).sum := by
    induction xs with
    | nil => rfl
    | cons k xs ih =>
      by_cases hk : k = 0 <;> simp [hk, ih, hzero]
  have hsum : (∑ t ∈ Finset.range r, cost (width t)) = cost 1 := by
    rw [← Fin.sum_univ_eq_sum_range (fun t => cost (width t)) r, ← List.sum_ofFn]
    have hm : (List.ofFn fun t : Fin r => cost (width t.val)) =
        (List.ofFn fun t : Fin r => width t.val).map cost := by rw [List.map_ofFn]; rfl
    rw [hm, ← hfilter]
    change ((positiveWidths width r).map cost).sum = _
    simp [hw]
  have hmarks : (marks : ℝ) = (((2 : ℝ) ^ q) ^ 2) ^ 2 := by
    rw [show marks = (2 : Nat) ^ (4 * q) from rfl, Nat.cast_pow, ← pow_mul, ← pow_mul]
    norm_num [Nat.mul_comm]
  unfold hiddenReplacementLoss
  change (∑ t ∈ Finset.range r, cost (width t)) + 2 * directBudget * Real.sqrt (1 / (marks : ℝ)) = _
  rw [hsum]
  simp only [cost, Nat.cast_one, one_mul]
  rw [Real.sqrt_div (by positivity : 0 ≤ (tests : ℝ)),
    Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one, hmarks, Real.sqrt_sq (by positivity)]
  ring

/-- With one paid query and b = 4q, the true minimax score lies between the
exact abstract cosecant sum and that sum plus the explicit replacement loss. -/
theorem hidden_one_query_cosecant_error {q r tests directBudget : Nat} {width : Nat → Nat}
    (hq : 0 < q) (hwidth : positiveWidths width r = [1]) (htests : 1 ≤ tests) :
    let a := (2 : Nat) ^ q - 1
    let best := hiddenOptimum a (2 ^ (4 * q)) width r tests directBudget
    0 ≤ best - oneQueryCosecantScore a ∧
      best - oneQueryCosecantScore a ≤ 2 * (Real.sqrt tests + directBudget) / ((2 : ℝ) ^ q) ^ 2 := by
  let a := (2 : Nat) ^ q - 1
  obtain ⟨ha, hretained, _⟩ := binary_rank_parameters hq
  obtain ⟨best, hb, hlo, hhi⟩ := hidden_optimum_compare_compact (a := a)
    (width := width) (r := r) (directBudget := directBudget) (by positivity : 0 < (2 : Nat) ^ (4 * q)) htests
  rw [hwidth] at hb
  have hsame (p : ℝ) :
      LinearBitAchieves a (widthFromList [1]) 1 p ↔ LinearBitAchieves a (fun _ => 1) 1 p := by
    rw [← gram_sdp_iff_linear_bit, ← gram_sdp_iff_linear_bit]
    apply gram_sdp_schedule_congr
    intro t ht
    interval_cases t
    rfl
  have hc (p : ℝ) : p ≤ best ↔ p ≤ oneQueryCosecantScore a := by
    rw [← hb p]
    change LinearBitAchieves a (widthFromList [1]) 1 p ↔ _
    rw [hsame, linear_bit_one_query_cosecant ha, hretained]
  have hb' : best = oneQueryCosecantScore a :=
    le_antisymm ((hc best).mp le_rfl) ((hc _).mpr le_rfl)
  rw [hb'] at hlo hhi
  change 0 ≤ hiddenOptimum a _ width r tests directBudget - oneQueryCosecantScore a ∧ _ 
  refine ⟨sub_nonneg.mpr hlo, ?_⟩
  have hu := hhi.trans (min_le_right _ _)
  rw [one_query_loss_eq q hwidth] at hu
  linarith only [hu]

/-- The logarithmic first-order expression with a finite-size error bound
from the cosecant sum and the explicit hidden-witness replacement. -/
theorem hidden_one_query_log_error {q r tests directBudget : Nat} {width : Nat → Nat}
    (hq : 0 < q) (hwidth : positiveWidths width r = [1]) (htests : 1 ≤ tests) :
    let a := (2 : Nat) ^ q - 1
    let L := (2 : ℝ) ^ q
    let best := hiddenOptimum a (2 ^ (4 * q)) width r tests directBudget
    |best - 1 / 2 - (2 / Real.pi * Real.log 2) * ((q : ℝ) / L)| ≤
      (Real.pi / 6 + 10 / Real.pi) / L + 2 * (Real.sqrt tests + directBudget) / L ^ 2 := by
  let a := (2 : Nat) ^ q - 1
  let L := (2 : ℝ) ^ q
  let best := hiddenOptimum a (2 ^ (4 * q)) width r tests directBudget
  obtain ⟨ha, hretained, hL⟩ := binary_rank_parameters hq
  have hlog := linear_bit_one_query_log_error (a := a) ha
  dsimp only at hlog
  rw [hretained, hL, Real.log_pow] at hlog
  obtain ⟨hdiff, herror⟩ := hidden_one_query_cosecant_error hq hwidth htests
  let main := (2 / Real.pi * Real.log 2) * ((q : ℝ) / L)
  have hmain : (2 / Real.pi) * ((q : ℝ) * Real.log 2) / L = main := by dsimp [main]; ring
  change |oneQueryCosecantScore a - 1 / 2 -
      (2 / Real.pi) * ((q : ℝ) * Real.log 2) / L| ≤ _ at hlog
  rw [hmain] at hlog
  change |best - 1 / 2 - main| ≤ _
  have he : best - 1 / 2 - main =
      (oneQueryCosecantScore a - 1 / 2 - main) + (best - oneQueryCosecantScore a) := by ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add hlog (by rwa [abs_of_nonneg hdiff]))

private theorem eventually_poly_scaled_small (d : Nat) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : Nat in atTop, 4 * ((q : ℝ) + 1) ^ d / (2 : ℝ) ^ q ≤ ε := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt d (show (1 : ℝ) < 2 by norm_num)
  have hscaled := h.const_mul (4 * (2 : ℝ) ^ d)
  rw [mul_zero] at hscaled
  filter_upwards [eventually_ge_atTop 1, hscaled.eventually_lt_const hε] with q hq hbound
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  calc
    _ ≤ 4 * (2 * (q : ℝ)) ^ d / (2 : ℝ) ^ q := by gcongr; linarith only [hq']
    _ = (4 * (2 : ℝ) ^ d) * ((q : ℝ) ^ d / (2 : ℝ) ^ q) := by rw [mul_pow]; ring
    _ ≤ _ := hbound.le

/-- Polynomial test and direct-query bounds preserve the one-query
advantage at the scale q divided by two to the q. -/
theorem hidden_one_query_weak_advantage (width : Nat → Nat → Nat)
    (r tests directBudget : Nat → Nat)
    (hwidth : ∀ q, positiveWidths (width q) (r q) = [1]) (htests : ∀ q, 1 ≤ tests q)
    (hpoly : ∃ d : Nat, ∀ᶠ q : Nat in atTop,
      (tests q : ℝ) ≤ ((q : ℝ) + 1) ^ d ∧ (directBudget q : ℝ) ≤ ((q : ℝ) + 1) ^ d) :
    ∃ lower upper : ℝ, 0 < lower ∧ 0 < upper ∧ ∀ᶠ q : Nat in atTop,
      let best := hiddenOptimum (2 ^ q - 1) (2 ^ (4 * q)) (width q) (r q) (tests q) (directBudget q)
      lower * ((q : ℝ) / (2 : ℝ) ^ q) ≤ best - 1 / 2 ∧
        best - 1 / 2 ≤ upper * ((q : ℝ) / (2 : ℝ) ^ q) := by
  let c := 2 / Real.pi * Real.log 2
  let C := Real.pi / 6 + 10 / Real.pi
  have hc : 0 < c := by dsimp [c]; exact mul_pos (by positivity) (Real.log_pos (by norm_num))
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨d, hd⟩ := hpoly
  have hlarge : ∀ᶠ q : Nat in atTop, 4 * C / c ≤ (q : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  refine ⟨c / 2, 3 * c / 2, by positivity, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hlarge, hd,
    eventually_poly_scaled_small d (show 0 < c / 4 by positivity)] with q hq hqC hpoly hpolySmall
  let L := (2 : ℝ) ^ q
  let best := hiddenOptimum (2 ^ q - 1) (2 ^ (4 * q)) (width q) (r q) (tests q) (directBudget q)
  have hL : 0 < L := by positivity
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have htest' : (1 : ℝ) ≤ tests q := by exact_mod_cast htests q
  have hsqrt : Real.sqrt (tests q) ≤ (tests q : ℝ) := Real.sqrt_le_self_iff.mpr (Or.inr htest')
  have hrem₁ : C / L ≤ c / 4 * ((q : ℝ) / L) := by
    have hb := (div_le_iff₀ hc).mp hqC
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hL.le
    linarith only [hb]
  have hrem₂ : 2 * (Real.sqrt (tests q) + directBudget q) / L ^ 2 ≤ c / 4 * ((q : ℝ) / L) := by
    have hb : 2 * (Real.sqrt (tests q) + directBudget q) ≤ 4 * ((q : ℝ) + 1) ^ d := by
      linarith only [hsqrt, hpoly.1, hpoly.2]
    calc
      _ ≤ 4 * ((q : ℝ) + 1) ^ d / L ^ 2 := div_le_div_of_nonneg_right hb (by positivity)
      _ = (4 * ((q : ℝ) + 1) ^ d / L) / L := by rw [sq, div_div]
      _ ≤ (c / 4) / L := div_le_div_of_nonneg_right hpolySmall hL.le
      _ ≤ _ := by
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ hL.le
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hq' (show 0 ≤ c / 4 by positivity)
  have he := hidden_one_query_log_error (directBudget := directBudget q)
    (Nat.lt_of_succ_le hq) (hwidth q) (htests q)
  change |best - 1 / 2 - c * ((q : ℝ) / L)| ≤ C / L +
    2 * (Real.sqrt (tests q) + directBudget q) / L ^ 2 at he
  have hb := abs_le.mp (he.trans (add_le_add hrem₁ hrem₂))
  change c / 2 * ((q : ℝ) / L) ≤ best - 1 / 2 ∧ best - 1 / 2 ≤ 3 * c / 2 * ((q : ℝ) / L)
  constructor <;> linarith only [hb.1, hb.2]

end NPOracle.OrderedWitness
