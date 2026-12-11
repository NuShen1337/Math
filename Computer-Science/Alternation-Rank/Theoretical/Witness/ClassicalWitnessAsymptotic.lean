import Theoretical.Witness.WitnessBatches
import Theoretical.Witness.WitnessThreshold
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Normed

open scoped BigOperators
open Filter

namespace NPOracle

private theorem balanced_capacity_le_mean_power {r m : Nat} (hr : 0 < r) :
    (balancedCapacity r m : ℝ) ≤ (1 + (m : ℝ) / (r : ℝ)) ^ r := by
  obtain ⟨xs, hlen, hsum, hprod⟩ :=
    (balanced_capacity_exact r m (balancedCapacity r m)).mpr le_rfl
  subst r
  let v (i : Fin xs.length) : ℝ := xs[i.val] + 1
  have hr' : 0 < (xs.length : ℝ) := by exact_mod_cast hr
  have hv (i : Fin xs.length) : 0 ≤ v i := by dsimp [v]; positivity
  have hsum' : (∑ i, v i) ≤ (m : ℝ) + (xs.length : ℝ) := by
    unfold v
    rw [Finset.sum_add_distrib]
    have hx : (∑ i : Fin xs.length, (xs[i.val] : ℝ)) ≤ m := by
      exact_mod_cast (show (∑ i : Fin xs.length, xs[i.val]) ≤ m by
        rw [← List.sum_ofFn, List.ofFn_getElem]
        exact hsum)
    simpa using add_le_add_right hx (xs.length : ℝ)
  have hmean := Real.geom_mean_le_arith_mean (Finset.univ : Finset (Fin xs.length)) (fun _ => (1 : ℝ))
    v (by simp) (by simpa using hr') (fun i _ => hv i)
  simp only [Real.rpow_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hmean
  have hp : 0 ≤ ∏ i, v i := Finset.prod_nonneg fun i _ => hv i
  have hp' := pow_le_pow_left₀ (Real.rpow_nonneg hp _) hmean xs.length
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp, inv_mul_cancel₀ hr'.ne', Real.rpow_one] at hp'
  have hprod' : (balancedCapacity xs.length m : ℝ) ≤ ∏ i, v i := by
    change (balancedCapacity xs.length m : ℝ) ≤ ∏ i : Fin xs.length, (↑xs[i.val] + 1 : ℝ)
    exact_mod_cast (show balancedCapacity xs.length m ≤ ∏ i : Fin xs.length, (xs[i.val] + 1) by
      rw [← List.prod_ofFn]
      rw [show (List.ofFn fun i : Fin xs.length => xs[i.val] + 1) = xs.map (· + 1) from
        List.ofFn_getElem_eq_map xs (· + 1)]
      exact hprod)
  calc
    _ ≤ ∏ i, v i := hprod'
    _ ≤ ((∑ i, v i) / (xs.length : ℝ)) ^ xs.length := hp'
    _ ≤ _ := by
      apply pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun i _ => hv i) hr'.le)
      rw [show 1 + (m : ℝ) / xs.length = ((m : ℝ) + xs.length) / xs.length by
        rw [add_div, div_self hr'.ne', add_comm]]
      exact div_le_div_of_nonneg_right hsum' hr'.le

/-- The capacity inequality in Q3a implies its explicit AM–GM root bound. -/
theorem hidden_batch_root_of_capacity {r m : Nat} {capacity : ℝ} (hr : 0 < r)
    (hcapacity : 0 ≤ capacity) (h : capacity ≤ balancedCapacity r m) :
    (r : ℝ) * (capacity ^ (1 / (r : ℝ)) - 1) ≤ m := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hc := Real.rpow_le_rpow hcapacity (h.trans (balanced_capacity_le_mean_power hr))
    (show 0 ≤ 1 / (r : ℝ) by positivity)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (show 0 ≤ 1 + (m : ℝ) / r by positivity),
    mul_one_div_cancel hr'.ne', Real.rpow_one] at hc
  have hsub : capacity ^ (1 / (r : ℝ)) - 1 ≤ (m : ℝ) / r := by linarith
  exact (mul_comm (r : ℝ) _).trans_le ((le_div_iff₀ hr').mp hsub)

private theorem balanced_capacity_le_full_power (r m : Nat) :
    balancedCapacity r m ≤ (m + 1) ^ r := by
  obtain ⟨xs, hlen, hsum, hcap⟩ :=
    (balanced_capacity_exact r m (balancedCapacity r m)).mpr le_rfl
  subst r
  refine hcap.trans ?_
  rw [← List.ofFn_getElem_eq_map, List.prod_ofFn]
  calc
    _ ≤ ∏ _ : Fin xs.length, (m + 1) := by
      apply Finset.prod_le_prod (fun i _ => ?_)
      have hmem : xs[i.val] ∈ xs := List.getElem_mem i.isLt
      exact Nat.succ_le_succ ((List.le_sum_of_mem hmem).trans hsum)
    _ = _ := by simp

private theorem eventually_polynomial_classical_loss (d : Nat) :
    ∀ᶠ q : Nat in atTop, ∀ (m budget : Nat), m ≤ (2 : Nat) ^ q →
      (budget : ℝ) ≤ (2 * (m : ℝ) + 1) * ((q : ℝ) + 1) ^ d →
      (((2 : Nat) ^ q - 1 : Nat) : ℝ) * budget / ((2 : Nat) ^ (4 * q) : Nat) ≤ 1 / 24 := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt d (show (1 : ℝ) < 2 by norm_num)
  have hscaled := h.const_mul (3 * (2 : ℝ) ^ d)
  rw [mul_zero] at hscaled
  filter_upwards [eventually_ge_atTop 1, hscaled.eventually_lt_const (show (0 : ℝ) < 1 / 24 by norm_num)]
    with q hq hsmall m budget hm hbudget
  let L := (2 : ℝ) ^ q
  let H := ((q : ℝ) + 1) ^ d
  have hL : 1 ≤ L := one_le_pow₀ (by norm_num)
  have hm' : (m : ℝ) ≤ L := by
    change (m : ℝ) ≤ (2 : ℝ) ^ q
    exact_mod_cast hm
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hA : (((2 : Nat) ^ q - 1 : Nat) : ℝ) ≤ L := by
    change (((2 : Nat) ^ q - 1 : Nat) : ℝ) ≤ (2 : ℝ) ^ q
    exact_mod_cast Nat.sub_le ((2 : Nat) ^ q) 1
  have hb : (budget : ℝ) ≤ 3 * L * H := by
    apply hbudget.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith
  have hmarks : (((2 : Nat) ^ (4 * q) : Nat) : ℝ) = L ^ 4 := by
    rw [Nat.cast_pow]
    change (2 : ℝ) ^ (4 * q) = L ^ 4
    rw [Nat.mul_comm, pow_mul]
  have hLH : 3 * H / L ≤ 1 / 24 := by
    calc
      _ ≤ 3 * (2 * (q : ℝ)) ^ d / L := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact pow_le_pow_left₀ (by positivity) (by linarith only [hq']) d
      _ = (3 * (2 : ℝ) ^ d) * ((q : ℝ) ^ d / (2 : ℝ) ^ q) := by rw [mul_pow]; dsimp [L]; ring
      _ ≤ _ := hsmall.le
  rw [hmarks]
  calc
    _ ≤ (L * (3 * L * H)) / L ^ 4 := by gcongr
    _ = (3 * H / L) / L := by field_simp
    _ ≤ (1 / 24 : ℝ) / L := div_le_div_of_nonneg_right hLH (by positivity)
    _ ≤ _ := (div_le_self (by norm_num) hL)

namespace WitnessBatchPlan

/-- The b = 4q completely negative family, with polynomial branch cost
and direct tests per query, eventually requires capacity at least 2^q/4. -/
theorem ordered_classical_capacity_eventually {Tape : Type} [Fintype Tape]
    (prior : Tape → ℝ) (hprior : ∀ t, 0 ≤ prior t) (hmass : ∑ t, prior t = 1)
    (r m budget : Nat → Nat) (d : Nat)
    (plans : (q : Nat) → Tape → WitnessBatchPlan (2 ^ q - 1) (2 ^ (4 * q)) (r q) (m q))
    (hcost : ∀ᶠ q : Nat in atTop, m q ≤ 2 ^ q ∧
      (budget q : ℝ) ≤ (2 * (m q : ℝ) + 1) * ((q : ℝ) + 1) ^ d)
    (hbudget : ∀ q i t z,
      (((plans q t).tree.trace (fun w => w.answer (OrderedWitness.active i) z)).map
        WitnessQuestion.cost).sum ≤ budget q)
    (hsucc : ∀ q i, (2 / 3 : ℝ) ≤ ∑ t, prior t * ∑ z, uniformPrior _ z *
      correctness OrderedWitness.active (plans q t) z i) :
    ∀ᶠ q : Nat in atTop, (2 : ℝ) ^ q / 4 ≤ balancedCapacity (r q) (m q) := by
  filter_upwards [eventually_polynomial_classical_loss d, hcost] with q hloss hcost
  let a := (2 : Nat) ^ q - 1
  let marks := (2 : Nat) ^ (4 * q)
  have hpositive : 0 < marks := by positivity
  have hatop : ∀ j : Fin a, OrderedWitness.active (Fin.last a) j := fun j => j.isLt
  have hmono : ∀ {i j : Fin (a + 1)}, i ≤ j → ∀ e, OrderedWitness.active i e → OrderedWitness.active j e :=
    fun h _ he => lt_of_lt_of_le he h
  have hc := hidden_batch_capacity prior hprior hmass hpositive OrderedWitness.active
    (fun {i j} h e he => hmono h e he) hatop (plans q) (budget q) (hbudget q) (2 / 3) (hsucc q)
  dsimp only at hc
  have hloss' := (min_le_right 1 _).trans (hloss (m q) (budget q) hcost.1 hcost.2)
  have hN : ((a : Nat) : ℝ) + 1 = (2 : ℝ) ^ q := by
    dsimp [a]
    rw [Nat.cast_sub (Nat.succ_le_of_lt (by positivity : 0 < (2 : Nat) ^ q)),
      Nat.cast_one, Nat.cast_pow]
    norm_num
  change (2 * (2 / 3 : ℝ) - 1 - 2 * min 1 ((a : ℝ) * (budget q : ℝ) / (marks : ℝ))) *
    ((a : ℝ) + 1) ≤ _ at hc
  rw [hN] at hc
  have hf : (1 / 4 : ℝ) ≤ 2 * (2 / 3 : ℝ) - 1 - 2 * min 1 ((a : ℝ) * budget q / (marks : ℝ)) := by
    linarith only [hloss']
  have hx := mul_le_mul_of_nonneg_right hf (show 0 ≤ (2 : ℝ) ^ q by positivity)
  rw [one_div, mul_comm, ← div_eq_mul_inv] at hx
  exact hx.trans hc

end WitnessBatchPlan

/-- The capacity lower bound gives the manuscript's fixed-round root formula. -/
theorem ordered_classical_root_lower {q r m : Nat} (hr : 0 < r)
    (h : (2 : ℝ) ^ q / 4 ≤ balancedCapacity r m) :
    (r : ℝ) * (((2 : ℝ) ^ q / 4) ^ (1 / (r : ℝ)) - 1) ≤ m :=
  hidden_batch_root_of_capacity hr (by positivity) h

/-- With one batch, the explicit family requires exponentially many NP questions. -/
theorem ordered_classical_one_batch_lower {q m : Nat}
    (h : (2 : ℝ) ^ q / 4 ≤ balancedCapacity 1 m) : (2 : ℝ) ^ q / 4 ≤ (m : ℝ) + 1 := by
  exact h.trans (by exact_mod_cast (by simpa using balanced_capacity_le_full_power 1 m))

/-- A polynomial query budget in the explicit family forces order q/log(q+1)
classical batches, with a constant depending only on the polynomial degree. -/
theorem ordered_classical_round_lower {q r m d : Nat} (hq : 4 ≤ q)
    (hm : m ≤ (q + 1) ^ d) (h : (2 : ℝ) ^ q / 4 ≤ balancedCapacity r m) :
    (Real.log 2 / (2 * ((d : ℝ) + 1))) * (q : ℝ) ≤
      (r : ℝ) * Real.log ((q : ℝ) + 1) := by
  have hcapacity' : (2 : ℝ) ^ q / 4 ≤ ((m : ℝ) + 1) ^ r := by
    exact h.trans (by exact_mod_cast balanced_capacity_le_full_power r m)
  have hq' : (4 : ℝ) ≤ q := by exact_mod_cast hq
  have hm' : (m : ℝ) + 1 ≤ ((q : ℝ) + 1) ^ (d + 1) := by
    have hp : (m : ℝ) ≤ ((q : ℝ) + 1) ^ d := by exact_mod_cast hm
    have h1 : (1 : ℝ) ≤ ((q : ℝ) + 1) ^ d := one_le_pow₀ (le_add_of_nonneg_left (by positivity))
    rw [pow_succ]
    nlinarith
  have hlog := Real.log_le_log (by positivity) (hcapacity'.trans (pow_le_pow_left₀ (by positivity) hm' r))
  rw [Real.log_div (by positivity) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : Nat) by norm_num, Real.log_pow]
    norm_num
  rw [h4, Nat.cast_succ] at hlog
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmult : ((q : ℝ) * Real.log 2) / 2 ≤ (r : ℝ) * (d + 1) * Real.log (q + 1) := by
    nlinarith only [hlog, mul_nonneg (sub_nonneg.mpr hq') hl2.le]
  rw [div_mul_eq_mul_div, ← div_div]
  apply (div_le_iff₀ (show 0 < (d : ℝ) + 1 by positivity)).mpr
  linarith only [hmult]

end NPOracle
