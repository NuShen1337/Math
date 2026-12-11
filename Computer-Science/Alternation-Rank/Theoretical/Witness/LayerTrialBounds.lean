import Theoretical.Witness.LayerTrial
import Theoretical.Quantum.QuantumRoundBounds
import Mathlib.Analysis.SpecificLimits.Normed

open scoped BigOperators Topology
open Filter

namespace NPOracle

namespace OracleDiagonal

open QuantumQuery

variable {B : Type} [Fintype B]

private theorem layerLoss_le (trial : LayerTrial B) (q H : Nat)
    (hr : trial.stages ≤ H)
    (hb : ∀ t < trial.stages, (trial.batch t).width ≤ H ∧ (trial.batch t).budget ≤ H) :
    trial.replacementLoss q ≤ 2 * (H : ℝ) ^ 2 / (2 : ℝ) ^ q := by
  let den : ℝ := 2 ^ q
  have hden : den ^ 2 ≤ ((2 ^ (4 * q) : Nat) : ℝ) := by
    dsimp [den]
    push_cast
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hterm (t : Nat) (ht : t < trial.stages) :
      2 * Real.sqrt ((trial.batch t).width * ((trial.batch t).budget : ℝ) / (2 ^ (4 * q) : Nat)) ≤
        2 * ((H : ℝ) / den) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [← Real.sqrt_sq (show 0 ≤ (H : ℝ) / den by positivity), div_pow]
    apply Real.sqrt_le_sqrt
    have hwidth : ((trial.batch t).width : ℝ) ≤ H := by exact_mod_cast (hb t ht).1
    have hbudget : ((trial.batch t).budget : ℝ) ≤ H := by exact_mod_cast (hb t ht).2
    exact div_le_div₀ (by positivity)
      (by simpa only [pow_two] using mul_le_mul hwidth hbudget (by positivity) (by positivity))
      (by positivity) hden
  calc
    _ ≤ ∑ _ ∈ Finset.range trial.stages, 2 * ((H : ℝ) / den) :=
      Finset.sum_le_sum fun t ht => hterm t (Finset.mem_range.mp ht)
    _ = (trial.stages : ℝ) * (2 * ((H : ℝ) / den)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (H : ℝ) * (2 * ((H : ℝ) / den)) := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by positivity)
    _ = _ := by dsimp [den]; ring

private theorem parts_twelfth (r k : Nat) :
    intervalParts r k (1 / 12) = max 1 (2304 * r ^ 2 * k) := by
  unfold intervalParts
  rw [show 16 * (r : ℝ) ^ 2 * k / (1 / 12 : ℝ) ^ 2 =
      ((2304 * r ^ 2 * k : Nat) : ℝ) by push_cast; ring, Nat.ceil_natCast]

private theorem single_stage_parts_le (trial : LayerTrial B) (H pos : Nat)
    (hH : 0 < H) (hp : pos < trial.stages) (hr : trial.stages ≤ H)
    (hwidth : (trial.batch pos).width ≤ H)
    (hzero : ∀ t < trial.stages, t ≠ pos → trial.paidWidth t = 0) :
    2 * (∏ t ∈ Finset.range trial.stages,
      intervalParts trial.stages (trial.paidWidth t) (1 / 12)) ≤ 4608 * H ^ 3 := by
  rw [Finset.prod_eq_single_of_mem pos (Finset.mem_range.mpr hp) (fun t ht hneq => by
    rw [hzero t (Finset.mem_range.mp ht) hneq, parts_twelfth]; simp), parts_twelfth]
  have hw : trial.paidWidth pos ≤ H := by
    unfold LayerTrial.paidWidth
    split
    · exact Nat.zero_le _
    · exact hwidth
  have hs : trial.stages ^ 2 * trial.paidWidth pos ≤ H ^ 3 := by
    rw [pow_succ H 2]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hr 2) hw
  have hmax : max 1 (2304 * trial.stages ^ 2 * trial.paidWidth pos) ≤ 2304 * H ^ 3 := by
    rw [max_le_iff, Nat.mul_assoc]
    exact ⟨Nat.succ_le_of_lt (by positivity), Nat.mul_le_mul_left _ hs⟩
  simpa only [← Nat.mul_assoc, show 2 * 2304 = 4608 by decide] using Nat.mul_le_mul_left 2 hmax

private theorem eventually_shifted_poly_lt_exp (d : Nat) (C ε : ℝ)
    (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ q : Nat in atTop, C * ((q : ℝ) + 1) ^ d / (2 : ℝ) ^ q < ε := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt d (show (1 : ℝ) < 2 by norm_num)
  have hscaled := h.const_mul (C * (2 : ℝ) ^ d)
  rw [mul_zero] at hscaled
  filter_upwards [eventually_ge_atTop 1, hscaled.eventually_lt_const hε] with q hq hbound
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  calc
    _ ≤ C * (2 * (q : ℝ)) ^ d / (2 : ℝ) ^ q := by
      gcongr
      linarith only [hq']
    _ = (C * (2 : ℝ) ^ d) * ((q : ℝ) ^ d / (2 : ℝ) ^ q) := by rw [mul_pow]; ring
    _ < _ := hbound

/-- Polynomially bounded, single-NP-batch trials fail on arbitrarily late
layers of one oracle, even with interleaved direct coherent oracle accesses. -/
theorem polynomial_single_batch_layer_separation (Basis : Nat → Nat → Type) [∀ m q, Fintype (Basis m q)]
    (trials : ∀ m q, LayerTrial (Basis m q))
    (hbudget : ∀ m, ∃ d : Nat, ∃ threshold : Nat, ∀ q ≥ threshold,
      (trials m q).stages ≤ (q + 1) ^ d ∧
      (∀ t < (trials m q).stages,
        ((trials m q).batch t).width ≤ (q + 1) ^ d ∧ ((trials m q).batch t).budget ≤ (q + 1) ^ d))
    (hsingle : ∀ m q, ∃ pos < (trials m q).stages,
      ∀ t < (trials m q).stages, t ≠ pos → (trials m q).paidWidth t = 0) :
    ∃ O : Oracle, ∀ m floor, ∃ q ≥ floor, (trials m q).score q O < 2 / 3 := by
  apply clocked_quantum_layer_separation Basis trials (2 / 3) (1 / 12) (by norm_num)
  intro m floor
  obtain ⟨d, threshold, hb⟩ := hbudget m
  have hsmall₁ := eventually_shifted_poly_lt_exp (2 * d) 2 (1 / 12) (by norm_num) (by norm_num)
  have hsmall₂ := eventually_shifted_poly_lt_exp (3 * d) 4608 1 (by norm_num) (by norm_num)
  obtain ⟨cutoff, hcutoff⟩ := eventually_atTop.mp (hsmall₁.and hsmall₂)
  let q := max cutoff (max threshold (floor + 1))
  have hqfloor : floor < q := (Nat.lt_succ_self _).trans_le
    ((le_max_right threshold _).trans (le_max_right cutoff _))
  have hqthresh : threshold ≤ q := (le_max_left threshold _).trans (le_max_right cutoff _)
  obtain ⟨hr, hparts⟩ := hb q hqthresh
  obtain ⟨pos, hpos, hzero⟩ := hsingle m q
  obtain ⟨hη, hsize⟩ := hcutoff q (le_max_left _ _)
  let H := (q + 1) ^ d
  have hH : 0 < H := by dsimp [H]; positivity
  have hη' : 2 * (H : ℝ) ^ 2 / (2 : ℝ) ^ q < 1 / 12 := by
    simpa only [H, Nat.cast_pow, Nat.cast_succ, pow_mul, Nat.mul_comm 2 d] using hη
  have hsize' : 4608 * H ^ 3 ≤ 2 ^ q := by
    have hp := (div_lt_iff₀ (show 0 < (2 : ℝ) ^ q by positivity)).mp hsize
    rw [one_mul] at hp
    have hp' : (4608 : ℝ) * (H : ℝ) ^ 3 ≤ (2 : ℝ) ^ q := by
      simpa only [H, Nat.cast_pow, Nat.cast_succ, pow_mul, Nat.mul_comm 3 d] using hp.le
    exact_mod_cast hp'
  refine ⟨q, hqfloor, Nat.zero_le pos |>.trans_lt hpos, ?_, ?_⟩
  · have hη'' := (layerLoss_le (trials m q) q H hr hparts).trans_lt hη'
    linarith only [hη'']
  · exact (single_stage_parts_le (trials m q) H pos hH hpos hr (hparts pos hpos).1 hzero).trans hsize'

private theorem paid_clog_le (trial : LayerTrial B) (q d : Nat) (hq : 1 ≤ q)
    (hw : ∀ t < trial.stages, (trial.batch t).width ≤ (q + 1) ^ d) :
    (∑ t ∈ Finset.range trial.stages, (Nat.clog 2 (trial.paidWidth t + 1) : ℝ)) ≤
      (2 * ((d : ℝ) + 1) / Real.log 2) * ((trial.paidRounds : ℝ) * Real.log ((q : ℝ) + 1)) := by
  let paid := (Finset.range trial.stages).filter fun t => 0 < trial.paidWidth t
  have hf :
      (∑ t ∈ paid, (Nat.clog 2 (trial.paidWidth t + 1) : ℝ)) =
        ∑ t ∈ Finset.range trial.stages, (Nat.clog 2 (trial.paidWidth t + 1) : ℝ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : 0 < trial.paidWidth t
    · rw [ite_eq_left ht]
    · have hz : trial.paidWidth t = 0 := by omega
      simp [hz]
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hc (t : Nat) (ht : t ∈ paid) :
      (Nat.clog 2 (trial.paidWidth t + 1) : ℝ) ≤
        2 * (((d : ℝ) + 1) * Real.logb 2 ((q : ℝ) + 1)) := by
    have htr := hw t (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)
    have hwidth : (trial.paidWidth t : ℝ) ≤ ((q : ℝ) + 1) ^ d := by
      unfold LayerTrial.paidWidth
      split
      · simpa only [Nat.cast_zero] using (show 0 ≤ ((q : ℝ) + 1) ^ d by positivity)
      · exact_mod_cast htr
    have hpow : (1 : ℝ) ≤ ((q : ℝ) + 1) ^ d := one_le_pow₀ (by linarith only [hq'])
    have hle : (trial.paidWidth t : ℝ) + 1 ≤ ((q : ℝ) + 1) ^ (d + 1) := by
      rw [pow_succ]
      calc
        _ ≤ ((q : ℝ) + 1) ^ d + 1 := add_le_add_left hwidth 1
        _ ≤ ((q : ℝ) + 1) ^ d * 2 := by linarith only [hpow]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hq']) (by positivity)
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hle
    rw [Real.logb_pow, Nat.cast_succ] at hlog
    exact (OrderedAdversary.clog_le_twice_logb _).trans
      (mul_le_mul_of_nonneg_left hlog (by norm_num))
  rw [← hf]
  calc
    _ ≤ ∑ _ ∈ paid, 2 * (((d : ℝ) + 1) * Real.logb 2 ((q : ℝ) + 1)) :=
      Finset.sum_le_sum hc
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Real.logb, show paid.card = trial.paidRounds from rfl]
      ring

/-- The growing-round separation allows different schedules on different
random tapes, with sublinear expected paid-round count times log length. -/
theorem growing_round_randomized_layer_separation
    (Seed : Nat → Nat → Type) [∀ m q, Fintype (Seed m q)]
    (Basis : ∀ m q, Seed m q → Type) [∀ m q s, Fintype (Basis m q s)]
    (trials : ∀ m q s, LayerTrial (Basis m q s)) (prior : ∀ m q, Seed m q → ℝ)
    (hp : ∀ m q s, 0 ≤ prior m q s) (hprior : ∀ m q, ∑ s, prior m q s = 1)
    (hbudget : ∀ m, ∃ d : Nat, ∃ threshold : Nat, ∀ q ≥ threshold,
      ∀ s, (trials m q s).stages ≤ (q + 1) ^ d ∧
      ∀ t < (trials m q s).stages,
        ((trials m q s).batch t).width ≤ (q + 1) ^ d ∧ ((trials m q s).batch t).budget ≤ (q + 1) ^ d)
    (hrounds : ∀ m (δ : ℝ), 0 < δ → ∃ threshold : Nat, ∀ q ≥ threshold,
      (∑ s, prior m q s * ((trials m q s).paidRounds : ℝ)) * Real.log ((q : ℝ) + 1) ≤ δ * (q : ℝ)) :
    ∃ O : Oracle, ∀ m floor, ∃ q ≥ floor, mixedTrialScore (prior m q) (trials m q) q O < 2 / 3 := by
  apply clocked_randomized_quantum_adversary_separation Seed Basis trials prior hp hprior
    (2 / 3) (5 / 12) (by norm_num) (by norm_num)
  intro m floor
  obtain ⟨d, budgetCutoff, hb⟩ := hbudget m
  let c : ℝ := 1 - 2 * Real.sqrt ((5 / 12) * (1 - 5 / 12))
  let M : ℝ := 2 * ((d : ℝ) + 1) / Real.log 2
  let κ : ℝ := c * Real.log 2 / (4 * (Real.pi + 1))
  let δ : ℝ := κ / (2 * M)
  have hl₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM : 0 < M := by dsimp [M]; positivity
  have hc : 0 < c := by
    have hs : Real.sqrt ((5 / 12 : ℝ) * (1 - 5 / 12)) < 1 / 2 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    dsimp [c]
    linarith only [hs]
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨roundCutoff, hround⟩ := hrounds m δ hδ
  obtain ⟨lossCutoff, hloss⟩ := eventually_atTop.mp
    (eventually_shifted_poly_lt_exp (2 * d) 2 (1 / 12) (by norm_num) (by norm_num))
  obtain ⟨logCutoff, hlogCutoff⟩ := exists_nat_ge (6 / Real.log 2)
  let q := max (floor + 1) (max budgetCutoff (max roundCutoff (max lossCutoff (max logCutoff 1))))
  have hqfloor : floor < q := by dsimp [q]; omega
  have hq : 1 ≤ q := by dsimp [q]; omega
  have resources := hb q (by dsimp [q]; omega)
  have hlo : 6 ≤ (q : ℝ) * Real.log 2 := by
    have hqlog : (logCutoff : ℝ) ≤ q := by
      exact_mod_cast (show logCutoff ≤ q by dsimp [q]; omega)
    exact (div_le_iff₀ hl₂).mp (hlogCutoff.trans hqlog)
  have lossBound : (2 : ℝ) * ((q : ℝ) + 1) ^ (2 * d) / (2 : ℝ) ^ q < 1 / 12 :=
    hloss q (by dsimp [q]; omega)
  have lossEach (s : Seed m q) : (trials m q s).replacementLoss q ≤
      (2 : ℝ) * ((q : ℝ) + 1) ^ (2 * d) / (2 : ℝ) ^ q := by
    simpa only [Nat.cast_pow, Nat.cast_succ, pow_mul, Nat.mul_comm 2 d] using
      layerLoss_le (trials m q s) q ((q + 1) ^ d) (resources s).1 (resources s).2
  have hη : (∑ s, prior m q s * (trials m q s).replacementLoss q) < 1 / 12 := by
    refine lt_of_le_of_lt ?_ lossBound
    calc
      _ ≤ ∑ s, prior m q s * ((2 : ℝ) * ((q : ℝ) + 1) ^ (2 * d) / (2 : ℝ) ^ q) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (lossEach s) (hp m q s)
      _ = _ := by rw [← Finset.sum_mul, hprior, one_mul]
  refine ⟨q, hqfloor, by linarith only [hη], ?_⟩
  have hpaid :
      (∑ s, prior m q s * ∑ t ∈ Finset.range (trials m q s).stages,
        (Nat.clog 2 ((trials m q s).paidWidth t + 1) : ℝ)) ≤
        M * ((∑ s, prior m q s * ((trials m q s).paidRounds : ℝ)) * Real.log ((q : ℝ) + 1)) := by
    have branch (s : Seed m q) := paid_clog_le (trials m q s) q d hq (fun t ht => ((resources s).2 t ht).1)
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s _
    calc
      _ ≤ prior m q s *
          (M * ((trials m q s).paidRounds * Real.log ((q : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left (branch s) (hp m q s)
      _ = _ := by ring
  have hround' := hround q (by dsimp [q]; omega)
  have hbound := hpaid.trans (mul_le_mul_of_nonneg_left hround' hM.le)
  have hscale : M * (δ * (q : ℝ)) = κ * (q : ℝ) / 2 := by
    dsimp only [δ]
    field_simp [hM.ne']
  rw [hscale] at hbound
  have hsize : ((2 ^ q - 1 : Nat) : ℝ) + 1 = (2 : ℝ) ^ q := by
    exact_mod_cast (Nat.sub_add_cancel (Nat.two_pow_pos q))
  have hweight := (abs_le.mp (OrderedAdversary.initial_weight_log_error (2 ^ q - 1))).1
  rw [hsize, Real.log_pow] at hweight
  have hhalfweight : (q : ℝ) * Real.log 2 / 2 ≤ OrderedAdversary.initialWeight (2 ^ q - 1) := by
    linarith only [hweight, hlo]
  have hκq : 0 < κ * (q : ℝ) := mul_pos hκ (Nat.cast_pos.mpr hq)
  calc
    _ ≤ κ * (q : ℝ) / 2 := hbound
    _ < κ * (q : ℝ) := by linarith only [hκq]
    _ = c * ((q : ℝ) * Real.log 2 / 2) / (2 * (Real.pi + 1)) := by
      dsimp [κ]
      field_simp [show Real.pi + 1 ≠ 0 from (show 0 < Real.pi + 1 by positivity).ne']
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhalfweight hc.le) (by positivity)

/-- The single-plan growing-round bound follows by using one random tape. -/
theorem growing_round_layer_separation (Basis : Nat → Nat → Type) [∀ m q, Fintype (Basis m q)]
    (trials : ∀ m q, LayerTrial (Basis m q))
    (hbudget : ∀ m, ∃ d : Nat, ∃ threshold : Nat, ∀ q ≥ threshold,
      (trials m q).stages ≤ (q + 1) ^ d ∧
      (∀ t < (trials m q).stages,
        ((trials m q).batch t).width ≤ (q + 1) ^ d ∧ ((trials m q).batch t).budget ≤ (q + 1) ^ d))
    (hrounds : ∀ m (δ : ℝ), 0 < δ → ∃ threshold : Nat, ∀ q ≥ threshold,
      ((trials m q).paidRounds : ℝ) * Real.log ((q : ℝ) + 1) ≤ δ * (q : ℝ)) :
    ∃ O : Oracle, ∀ m floor, ∃ q ≥ floor, (trials m q).score q O < 2 / 3 := by
  have budgets (m : Nat) : ∃ d : Nat, ∃ threshold : Nat, ∀ q ≥ threshold,
      ∀ _ : Unit, (trials m q).stages ≤ (q + 1) ^ d ∧
      ∀ t < (trials m q).stages,
        ((trials m q).batch t).width ≤ (q + 1) ^ d ∧ ((trials m q).batch t).budget ≤ (q + 1) ^ d := by
    obtain ⟨d, cutoff, h⟩ := hbudget m
    exact ⟨d, cutoff, fun q hq _ => h q hq⟩
  simpa [mixedTrialScore] using growing_round_randomized_layer_separation
    (fun _ _ => Unit) (fun m q _ => Basis m q) (fun m q _ => trials m q)
    (fun _ _ _ => 1) (by intros; norm_num) (by intros; simp) budgets (by simpa using hrounds)

end OracleDiagonal

end NPOracle
