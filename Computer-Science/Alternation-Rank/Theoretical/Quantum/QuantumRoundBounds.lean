import Theoretical.Quantum.QuantumIntervals
import Theoretical.Quantum.OrderedAdversary
import Theoretical.Quantum.OrderedBitAdversary
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.NumberTheory.Harmonic.Bounds

open scoped BigOperators

namespace NPOracle

private theorem batch_mean_eq (r : Nat) (width : Nat → Nat) (hr : 0 < r) :
    (∑ t ∈ Finset.range r, ((width t : ℝ) + 1)) / (r : ℝ) =
      1 + (∑ t ∈ Finset.range r, (width t : ℝ)) / (r : ℝ) := by
  rw [Finset.sum_add_distrib]
  simp [add_div, Nat.ne_of_gt hr, add_comm]

private theorem batch_product_le (r : Nat) (width : Nat → Nat) (hr : 0 < r) :
    (∏ t ∈ Finset.range r, ((width t : ℝ) + 1)) ≤
      (1 + (∑ t ∈ Finset.range r, (width t : ℝ)) / (r : ℝ)) ^ r := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have h := Real.geom_mean_le_arith_mean (Finset.range r) (fun _ => (1 : ℝ))
    (fun t => (width t : ℝ) + 1) (by simp) (by simpa using hr') (fun _ _ => by positivity)
  simp only [Real.rpow_one, one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, batch_mean_eq r width hr] at h
  have hp : 0 ≤ ∏ t ∈ Finset.range r, ((width t : ℝ) + 1) := by positivity
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hp _) h r
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp, inv_mul_cancel₀ hr'.ne',
    Real.rpow_one] at hpow
  exact hpow

namespace QuantumQuery

private theorem intervalParts_le (r k : Nat) (γ : ℝ) :
    (intervalParts r k γ : ℝ) ≤ (16 * (r : ℝ) ^ 2 / γ ^ 2 + 1) * ((k : ℝ) + 1) := by
  have hc : 0 ≤ 16 * (r : ℝ) ^ 2 / γ ^ 2 := by positivity
  have hx : 0 ≤ 16 * (r : ℝ) ^ 2 * (k : ℝ) / γ ^ 2 := by positivity
  have hk : 0 ≤ (k : ℝ) := by positivity
  unfold intervalParts
  rw [Nat.cast_max, max_le_iff, Nat.cast_one]
  refine ⟨?_, (Nat.ceil_lt_add_one hx).le.trans ?_⟩
  · nlinarith [mul_nonneg hc hk]
  · rw [mul_div_right_comm]
    nlinarith

/-- Total fixed-schedule query cost in the interval hybrid bound for ordered parity. -/
theorem fixed_round_budget_lower {a r : Nat} {width : Nat → Nat} {γ : ℝ}
    (hγ : 0 < γ) (hr : 0 < r)
    (h : Achieves (thresholdAnswer (a := a)) parityLabel width r (1 / 2 + γ)) :
    (r : ℝ) * ((((a : ℝ) + 1) / 2) ^ (1 / (r : ℝ)) /
      (16 * (r : ℝ) ^ 2 / γ ^ 2 + 1) - 1) <
      ∑ t ∈ Finset.range r, (width t : ℝ) := by
  let C : ℝ := 16 * (r : ℝ) ^ 2 / γ ^ 2 + 1
  let m : ℝ := ∑ t ∈ Finset.range r, (width t : ℝ)
  have hC : 0 < C := by dsimp [C]; positivity
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hmean : 0 ≤ 1 + m / (r : ℝ) := by positivity
  have hn : (a : ℝ) + 1 < 2 * ∏ t ∈ Finset.range r, (intervalParts r (width t) γ : ℝ) := by
    exact_mod_cast fixed_round_interval_lower hγ hr h
  have hprod : (∏ t ∈ Finset.range r, (intervalParts r (width t) γ : ℝ)) ≤
      (C * (1 + m / (r : ℝ))) ^ r := by
    calc
      _ ≤ ∏ t ∈ Finset.range r, C * ((width t : ℝ) + 1) :=
        Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => intervalParts_le r (width i) γ
      _ = C ^ r * ∏ t ∈ Finset.range r, ((width t : ℝ) + 1) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      _ ≤ C ^ r * (1 + m / (r : ℝ)) ^ r :=
        mul_le_mul_of_nonneg_left (batch_product_le r width hr) (by positivity)
      _ = (C * (1 + m / (r : ℝ))) ^ r := (mul_pow _ _ _).symm
  have hroot := Real.rpow_lt_rpow (x := ((a : ℝ) + 1) / 2)
    (y := (C * (1 + m / (r : ℝ))) ^ r) (by positivity)
    ((div_lt_iff₀ (by norm_num)).mpr (by nlinarith only [hn, hprod]))
    (show 0 < 1 / (r : ℝ) from by positivity)
  change (((a : ℝ) + 1) / 2) ^ (1 / (r : ℝ)) <
    ((C * (1 + m / (r : ℝ))) ^ r) ^ (1 / (r : ℝ)) at hroot
  rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hC.le hmean),
    mul_one_div_cancel hr'.ne', Real.rpow_one] at hroot
  have hdiv := (div_lt_iff₀ hC).mpr (by rwa [mul_comm] : _ < (1 + m / (r : ℝ)) * C)
  have hsub : (((a : ℝ) + 1) / 2) ^ (1 / (r : ℝ)) / C - 1 < m / (r : ℝ) := by
    linarith only [hdiv]
  exact (mul_comm (r : ℝ) _).trans_lt ((lt_div_iff₀ hr').mp hsub)

/-- An explicit power lower bound once the rank interval exceeds the fixed-round cutoff. -/
theorem fixed_round_power_lower {a r : Nat} {width : Nat → Nat} {γ : ℝ}
    (hγ : 0 < γ) (hr : 0 < r)
    (h : Achieves (thresholdAnswer (a := a)) parityLabel width r (1 / 2 + γ))
    (hsize : 2 * (2 * (16 * (r : ℝ) ^ 2 / γ ^ 2 + 1)) ^ r ≤ (a : ℝ) + 1) :
    (r : ℝ) * ((((a : ℝ) + 1) / 2) ^ (1 / (r : ℝ))) /
      (2 * (16 * (r : ℝ) ^ 2 / γ ^ 2 + 1)) < ∑ t ∈ Finset.range r, (width t : ℝ) := by
  let C : ℝ := 16 * (r : ℝ) ^ 2 / γ ^ 2 + 1
  let R : ℝ := (((a : ℝ) + 1) / 2) ^ (1 / (r : ℝ))
  have hC : 0 < C := by dsimp [C]; positivity
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hbase : 0 ≤ 2 * C := by positivity
  have hp : (2 * C) ^ r ≤ ((a : ℝ) + 1) / 2 := by
    apply (le_div_iff₀ (by norm_num)).mpr
    rwa [mul_comm]
  have hR := Real.rpow_le_rpow (pow_nonneg hbase r) hp (show 0 ≤ 1 / (r : ℝ) by positivity)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hbase, mul_one_div_cancel hr'.ne', Real.rpow_one] at hR
  change 2 * C ≤ R at hR
  have hx : 2 ≤ R / C := (le_div_iff₀ hC).mpr hR
  have hb : R / (2 * C) ≤ R / C - 1 := by
    rw [mul_comm (2 : ℝ), ← div_div]
    linarith only [hx]
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left hb hr'.le).trans_lt (fixed_round_budget_lower hγ hr h)

end QuantumQuery

namespace OrderedAdversary

theorem clog_le_twice_logb (k : Nat) :
    (Nat.clog 2 (k + 1) : ℝ) ≤ 2 * Real.logb 2 ((k : ℝ) + 1) := by
  by_cases hk : k = 0
  · simp [hk]
  have hk' : 1 < k + 1 := by omega
  have hp := Nat.pow_pred_clog_lt_self (b := 2) (by decide) hk'
  have hp' : (2 : ℝ) ^ (Nat.clog 2 (k + 1) - 1) < (k : ℝ) + 1 := by exact_mod_cast hp
  have hlog := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hp'
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  have hc : 1 ≤ Nat.clog 2 (k + 1) := by
    by_contra! h
    have hz : Nat.clog 2 (k + 1) ≤ 0 := by omega
    have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hz
    simp at this
    omega
  rw [Nat.cast_sub hc, Nat.cast_one] at hlog
  have h₁ : 1 ≤ Real.logb 2 ((k : ℝ) + 1) := by
    calc
      1 = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by norm_num)
        (by exact_mod_cast (show 2 ≤ k + 1 by omega))
  linarith only [hlog, h₁]

private theorem round_budget_from_clog {a r : Nat} {width : Nat → Nat} {c : ℝ}
    (hr : 0 < r)
    (h : c * initialWeight a / (2 * (Real.pi + 1)) ≤
      ∑ t ∈ Finset.range r, (Nat.clog 2 (width t + 1) : ℝ)) :
    c * initialWeight a / (4 * (Real.pi + 1)) ≤
      (r : ℝ) * Real.logb 2 (1 + (∑ t ∈ Finset.range r, (width t : ℝ)) / (r : ℝ)) := by
  have hsum := Finset.sum_le_sum (s := Finset.range r) fun t _ => clog_le_twice_logb (width t)
  rw [← Finset.mul_sum] at hsum
  have hprodLog :
      (∑ t ∈ Finset.range r, Real.logb 2 ((width t : ℝ) + 1)) =
        Real.logb 2 (∏ t ∈ Finset.range r, ((width t : ℝ) + 1)) := by
    simp only [Real.logb]
    rw [← Finset.sum_div, Real.log_prod (fun _ _ => by positivity)]
  rw [hprodLog] at hsum
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
    (batch_product_le r width hr)
  rw [Real.logb_pow] at hlog
  have hden : 4 * (Real.pi + 1) = (2 * (Real.pi + 1)) * 2 := by ring
  rw [hden, ← div_div]
  linarith only [h, hsum, hlog]

/-- The phase adversary bound in terms of the number of rounds and total queries. -/
theorem phase_round_budget_lower {B : Type} [Fintype B] {a r : Nat} {width : Nat → Nat}
    (P : PhasePlan B a width) (hr : 0 < r) (ε : ℝ)
    (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2) (out : B → Bool)
    (hs : ∀ i, 1 - ε ≤ eventProbability (fun b => out b = parityLabel i) (P.state r i)) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * initialWeight a / (4 * (Real.pi + 1)) ≤
      (r : ℝ) * Real.logb 2 (1 + (∑ t ∈ Finset.range r, (width t : ℝ)) / (r : ℝ)) :=
  round_budget_from_clog hr (phase_adversary_lower P r ε hε hhalf out hs)

open QuantumQuery in
/-- The round and total-query inequality for mixtures of bit-query plans. -/
theorem bit_mixture_round_budget_lower {Ω B : Type} [Fintype Ω] [Fintype B]
    {a r : Nat} {width : Nat → Nat} (P : Ω → Plan (Fin (a + 2)) B width) (hr : 0 < r)
    (prior : Ω → ℝ) (hp : ∀ z, 0 ≤ prior z) (hprior : ∑ z, prior z = 1)
    (ε : ℝ) (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2)
    (hs : ∀ i, 1 - ε ≤ ∑ z, prior z *
      eventProbability (fun b => (P z).output b = parityLabel i) ((P z).state r (thresholdAnswer i))) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * initialWeight a / (4 * (Real.pi + 1)) ≤
      (r : ℝ) * Real.logb 2 (1 + (∑ t ∈ Finset.range r, (width t : ℝ)) / (r : ℝ)) :=
  round_budget_from_clog hr (bit_mixture_adversary_lower P prior hp hprior ε hε hhalf hs)

private theorem odd_harmonic_sum (n : Nat) :
    (∑ j ∈ Finset.range n, oddReciprocal (j + 1)) =
      (harmonic n : ℝ) - (harmonic (n / 2) : ℝ) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    by_cases h : (n + 1) % 2 = 1
    · rw [show (n + 1) / 2 = n / 2 by omega]
      simp only [oddReciprocal, h, ite_true, one_div]
      ring
    · rw [show (n + 1) / 2 = n / 2 + 1 by omega, harmonic_succ,
        Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
      simp only [oddReciprocal, h, ite_false, add_zero]
      have htwo : (n + 1 : Nat) = 2 * (n / 2 + 1) := by omega
      have hinv : ((n + 1 : Nat) : ℝ)⁻¹ = (((n / 2 + 1 : Nat) : ℝ)⁻¹) / 2 := by
        rw [htwo, Nat.cast_mul, Nat.cast_ofNat, mul_inv_rev, div_eq_mul_inv]
      rw [hinv]
      ring

private theorem harmonic_le_one_add_log_succ (n : Nat) :
    (harmonic n : ℝ) ≤ 1 + Real.log ((n : ℝ) + 1) := by
  by_cases h : n = 0
  · simp [h]
  · have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    linarith only [harmonic_le_one_add_log n, Real.log_le_log hn (le_add_of_nonneg_right zero_le_one)]

/-- The adversary's initial progress differs from the natural logarithm by at most three. -/
theorem initial_weight_log_error (a : Nat) :
    |initialWeight a - Real.log ((a : ℝ) + 1)| ≤ 3 := by
  let indicator (j : Nat) : ℝ := if (j + 1) % 2 = 1 then 1 else 0
  let N : ℝ := (a : ℝ) + 1
  have hN : 0 < N := by dsimp [N]; positivity
  have hmass :
      initialWeight a = 2 * (harmonic a : ℝ) - (harmonic (a / 2) : ℝ) -
        (2 / N) * ∑ j ∈ Finset.range a, indicator j := by
    rw [initial_weight_odd_sum, Finset.sum_range_succ, sub_self, zero_mul, add_zero]
    change (2 / N) * _ = _
    have hterm (j : Nat) :
        ((a : ℝ) - j) * oddReciprocal (j + 1) = N * oddReciprocal (j + 1) - indicator j := by
      by_cases h : (j + 1) % 2 = 1
      · simp only [oddReciprocal, indicator, h, ite_true, Nat.cast_add, Nat.cast_one, N]
        field_simp
        ring
      · simp [oddReciprocal, indicator, h]
    simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, odd_harmonic_sum]
    field_simp [hN.ne']
  have hsum₀ : 0 ≤ ∑ j ∈ Finset.range a, indicator j :=
    Finset.sum_nonneg fun j _ => by dsimp [indicator]; split <;> norm_num
  have hsum₁ : (∑ j ∈ Finset.range a, indicator j) ≤ (a : ℝ) := by
    calc
      _ ≤ ∑ _ ∈ Finset.range a, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => by dsimp [indicator]; split <;> norm_num
      _ = _ := by simp
  have hc₀ : 0 ≤ (2 / N) * ∑ j ∈ Finset.range a, indicator j := by positivity
  have hc₂ : (2 / N) * (∑ j ∈ Finset.range a, indicator j) ≤ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hN]
    dsimp [N]
    linarith only [hsum₁]
  have hlog₁ : Real.log N ≤ (harmonic a : ℝ) := by simpa [N] using log_add_one_le_harmonic a
  have hlog₁' : (harmonic a : ℝ) ≤ 1 + Real.log N := harmonic_le_one_add_log_succ a
  have hb₁ : Real.log (((a / 2 : Nat) : ℝ) + 1) ≤ (harmonic (a / 2) : ℝ) := by
    simpa using log_add_one_le_harmonic (a / 2)
  have hb₁' : (harmonic (a / 2) : ℝ) ≤ 1 + Real.log (((a / 2 : Nat) : ℝ) + 1) :=
    harmonic_le_one_add_log_succ (a / 2)
  have hsmall : Real.log (((a / 2 : Nat) : ℝ) + 1) ≤ Real.log N := by
    apply Real.log_le_log (by positivity)
    dsimp [N]
    exact_mod_cast (show a / 2 + 1 ≤ a + 1 by omega)
  have hlarge : Real.log N ≤ Real.log 2 + Real.log (((a / 2 : Nat) : ℝ) + 1) := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity)]
    apply Real.log_le_log hN
    dsimp [N]
    exact_mod_cast (show a + 1 ≤ 2 * (a / 2 + 1) by omega)
  have hlog₂ : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  rw [abs_le, hmass]
  constructor <;> linarith only [hc₀, hc₂, hlog₁, hlog₁', hb₁, hb₁', hsmall, hlarge, hlog₂]

/-- An exponential rank interval and polynomial total query budget force
a number of rounds proportional to the size exponent divided by its logarithm. -/
theorem phase_polynomial_budget_round_lower {B : Type} [Fintype B]
    {a r q d : Nat} {width : Nat → Nat} (P : PhasePlan B a width) (hr : 0 < r) (ε : ℝ)
    (hε : 0 ≤ ε) (hhalf : ε < 1 / 2) (out : B → Bool)
    (hs : ∀ i, 1 - ε ≤ eventProbability (fun b => out b = parityLabel i) (P.state r i))
    (hq : 2 ≤ q) (hqlog : 6 ≤ (q : ℝ) * Real.log 2)
    (hsize : 2 ^ q ≤ a + 1) (hm : (∑ t ∈ Finset.range r, width t) ≤ q ^ d) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * ((q : ℝ) * Real.log 2) /
      (8 * (Real.pi + 1) * ((d : ℝ) + 1) * Real.logb 2 q) ≤ (r : ℝ) := by
  let c := 1 - 2 * Real.sqrt (ε * (1 - ε))
  let L := ((d : ℝ) + 1) * Real.logb 2 q
  have hsqrt : Real.sqrt (ε * (1 - ε)) < 1 / 2 := by
    apply (Real.sqrt_lt' (by norm_num)).mpr
    nlinarith only [sq_pos_of_ne_zero (show ε - 1 / 2 ≠ 0 by linarith only [hhalf])]
  have hc : 0 < c := by dsimp [c]; linarith only [hsqrt]
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hql : 0 < Real.logb 2 q := Real.logb_pos (by norm_num) (by linarith)
  have hL : 0 < L := by dsimp [L]; positivity
  have hsz : (2 : ℝ) ^ q ≤ (a : ℝ) + 1 := by exact_mod_cast hsize
  have hln := Real.log_le_log (by positivity) hsz
  rw [Real.log_pow] at hln
  have hweight : (q : ℝ) * Real.log 2 / 2 ≤ initialWeight a := by
    have h := (abs_le.mp (initial_weight_log_error a)).1
    linarith only [h, hqlog, hln]
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hm' : (∑ t ∈ Finset.range r, (width t : ℝ)) ≤ (q : ℝ) ^ d := by exact_mod_cast hm
  have hbase : 1 + (∑ t ∈ Finset.range r, (width t : ℝ)) / (r : ℝ) ≤ (q : ℝ) ^ (d + 1) := by
    have hsum : 0 ≤ ∑ t ∈ Finset.range r, (width t : ℝ) := by positivity
    have hdiv := div_le_self hsum hr'
    have hp : 1 ≤ (q : ℝ) ^ d := one_le_pow₀ (by linarith only [hq'])
    calc
      _ ≤ 1 + (q : ℝ) ^ d := add_le_add_right (hdiv.trans hm') 1
      _ ≤ (q : ℝ) ^ d * 2 := by linarith only [hp]
      _ ≤ (q : ℝ) ^ d * q := mul_le_mul_of_nonneg_left hq' (by positivity)
      _ = _ := (pow_succ _ _).symm
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hbase
  rw [Real.logb_pow, Nat.cast_succ] at hlog
  have h := phase_round_budget_lower P hr ε hε hhalf.le out hs
  have hupper : c * initialWeight a / (4 * (Real.pi + 1)) ≤ (r : ℝ) * L :=
    h.trans (mul_le_mul_of_nonneg_left hlog (by positivity))
  have hlower := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hweight hc.le)
    (show 0 ≤ 4 * (Real.pi + 1) by positivity)
  have hbudget := hlower.trans hupper
  rw [show 8 * (Real.pi + 1) * ((d : ℝ) + 1) * Real.logb 2 q =
    8 * (Real.pi + 1) * L by dsimp [L]; ring]
  apply (div_le_iff₀ (show 0 < 8 * (Real.pi + 1) * L by positivity)).mpr
  have h₄ := (div_le_iff₀ (show 0 < 4 * (Real.pi + 1) by positivity)).mp hbudget
  dsimp only [c] at h₄
  nlinarith only [h₄]

end OrderedAdversary

end NPOracle
