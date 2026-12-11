import Theoretical.Machines.Core.FixedBatchAdviceModel
import Theoretical.Hierarchy.Advice.FiniteConcentration
import Theoretical.Hierarchy.Advice.BatchAdvice
import Mathlib.Algebra.Order.Floor.Semiring

open scoped BigOperators

namespace NPOracle.BatchAdvice

open FiniteConcentration

variable {Input Tape : Type} [Fintype Input] [Fintype Tape] [Nonempty Tape]

private theorem event_count_sum {A : Type} [Fintype A] (P : A → Prop) :
    eventCount A P = ∑ a : A, @ite Nat (P a) (Classical.propDecidable _) 1 0 := by
  classical
  unfold eventCount
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

private theorem count_le_card {A : Type} [Fintype A] (P : A → Prop) :
    eventCount A P ≤ Fintype.card A := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_univ : _)

omit [Fintype Input] [Fintype Tape] [Nonempty Tape] in
private theorem yes_score_bounds {q : Nat} (answer : Input → Tape → Fin q → Bool)
    (x : Input) (tape : Tape) : 0 ≤ yesScore answer x tape ∧ yesScore answer x tape ≤ 1 := by
  unfold yesScore
  refine ⟨by positivity, ?_⟩
  by_cases hq : q = 0
  · simp [hq]
  · have hq' : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq
    apply (div_le_iff₀ hq').mpr
    rw [one_mul]
    exact_mod_cast (count_le_card (fun j : Fin q => answer x tape j = true)).trans_eq (Fintype.card_fin q)

omit [Fintype Input] [Fintype Tape] [Nonempty Tape] in
private theorem sum_yes_scores {q t : Nat} (answer : Input → Tape → Fin q → Bool)
    (x : Input) (tapes : Fin t → Tape) :
    (∑ i, yesScore answer x (tapes i)) =
      (yesCount (fun i => answer x (tapes i)) : ℝ) / q := by
  classical
  unfold yesScore yesCount
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum]
  congr 1
  simp only [event_count_sum, Fintype.sum_prod_type]

omit [Fintype Input] [Fintype Tape] [Nonempty Tape] in
private theorem sum_bounded_scores {q t : Nat} (label : Input → Bool)
    (answer : Input → Tape → Fin q → Bool) (out : Input → Tape → (Fin q → Bool) → Bool)
    (x : Input) (tapes : Fin t → Tape) :
    (∑ i, boundedScore label answer out x (tapes i)) =
      (correctCount (fun i => out x (tapes i)) (fun i => answer x (tapes i)) (label x) : ℝ) := by
  classical
  unfold correctCount
  rw [event_count_sum, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by
    by_cases h : out x (tapes i) (answer x (tapes i)) = label x <;> simp [boundedScore, h]

omit [Fintype Input] [Nonempty Tape] in
private theorem normalized_mean_formula {q : Nat} (answer : Input → Tape → Fin q → Bool) (x : Input) :
    uniformMean (yesScore answer x) =
      ((∑ j : Fin q, (eventCount Tape (fun tape => answer x tape j = true) : ℝ) / Fintype.card Tape) / q) := by
  classical
  unfold uniformMean yesScore
  let bit (t : Tape) (j : Fin q) : ℝ := if answer x t j = true then 1 else 0
  have hrow (t : Tape) : (eventCount (Fin q) (fun j => answer x t j = true) : ℝ) = ∑ j, bit t j := by
    rw [event_count_sum, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ => by by_cases h : answer x t j = true <;> simp [bit, h]
  calc
    _ = (∑ t : Tape, uniformPrior Tape t * ∑ j : Fin q, bit t j) / q := by
      simp only [hrow, div_eq_mul_inv]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
    _ = _ := by
      congr 1
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by
        rw [← uniformPrior_event]
        exact Finset.sum_congr rfl fun t _ => by by_cases h : answer x t j = true <;> simp [bit, h]

omit [Fintype Input] [Nonempty Tape] in
/-- Equal answer marginals at each padded query position imply the
common expected YES count required by the advice argument. -/
theorem equal_answer_marginals_mean {q : Nat} (answer : Input → Tape → Fin q → Bool)
    (hmarginal : ∀ x y j, eventCount Tape (fun tape => answer x tape j = true) =
      eventCount Tape (fun tape => answer y tape j = true)) (x y : Input) :
    uniformMean (yesScore answer x) = uniformMean (yesScore answer y) := by
  rw [normalized_mean_formula, normalized_mean_formula]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [hmarginal x y j]

private theorem avoids_all_events {A I : Type} [Fintype A] [Fintype I] [Nonempty A]
    (bad : I → A → Prop) (p : ℝ)
    (h : ∀ i, (eventCount A (bad i) : ℝ) / Fintype.card A ≤ p)
    (hsmall : (Fintype.card I : ℝ) * p < 1) :
    ∃ a, ∀ i, ¬bad i a := by
  classical
  let block (i : I) := @Finset.filter A (bad i) (fun _ => Classical.propDecidable _) Finset.univ
  have hcard : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  by_contra! hn
  have hfull : (Finset.univ : Finset I).biUnion block = Finset.univ := by
    ext a
    simpa [block] using hn a
  have hsum : (Fintype.card A : ℝ) ≤ ∑ i : I, (eventCount A (bad i) : ℝ) := by
    exact_mod_cast (show Fintype.card A ≤ ∑ i : I, eventCount A (bad i) by
      rw [← Finset.card_univ, ← hfull]
      exact Finset.card_biUnion_le)
  have hupper : (∑ i : I, (eventCount A (bad i) : ℝ)) ≤ (Fintype.card I : ℝ) * p * Fintype.card A := by
    calc
      _ ≤ ∑ _ : I, p * Fintype.card A := Finset.sum_le_sum fun i _ => (div_le_iff₀ hcard).mp (h i)
      _ = _ := by simp [mul_assoc]
  nlinarith only [hsum.trans hupper, mul_lt_mul_of_pos_right hsmall hcard]

omit [Fintype Tape] [Nonempty Tape] in
private theorem advice_exp_bound (n q : Nat) (hq : 0 < q)
    (hInput : Fintype.card Input ≤ 2 ^ n) :
    (Fintype.card (Input × Fin 3) : ℝ) *
      Real.exp (-((1 / (20 * (q : ℝ))) ^ 2 * adviceTapeCount n q / 4)) < 1 := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hexp : (1 / (20 * (q : ℝ))) ^ 2 * adviceTapeCount n q / 4 = 3 * ((n : ℝ) + 1) := by
    have ht : (adviceTapeCount n q : ℝ) = 4800 * ((n : ℝ) + 1) * (q : ℝ) ^ 2 := by
      norm_cast
    rw [ht]
    field_simp
    ring
  rw [hexp, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  have hin : (Fintype.card Input : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hInput
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    norm_num at h
    exact h
  have hthree : (3 : ℝ) ≤ Real.exp 2 := by
    have h := Real.add_one_le_exp (2 : ℝ)
    norm_num at h
    exact h
  have hn := (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) htwo n)
  rw [← Real.exp_nat_mul, mul_one] at hn
  calc
    _ ≤ (Real.exp (n : ℝ) * Real.exp 2) * Real.exp (-(3 * ((n : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (hin.trans hn) hthree (by norm_num) (by positivity)) (by positivity)
    _ < Real.exp 0 := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_lt_exp.mpr
      linarith only [Nat.cast_nonneg (α := ℝ) n]
    _ = _ := Real.exp_zero

/-- A single polynomial-length sequence of tapes preserves the true
majority and bounds the YES-occurrence count on every input. -/
theorem fixed_advice_tapes (inputBits q : Nat) (hq : 0 < q) (hin : Fintype.card Input ≤ 2 ^ inputBits)
    (label : Input → Bool) (answer : Input → Tape → Fin q → Bool)
    (out : Input → Tape → (Fin q → Bool) → Bool) (expectation : ℝ)
    (hmean : ∀ x, uniformMean (yesScore answer x) = expectation)
    (hcorrect : ∀ x, (99 / 100 : ℝ) ≤ uniformMean (boundedScore label answer out x)) :
    let t := adviceTapeCount inputBits q
    ∃ tapes : Fin t → Tape, ∀ x,
      9 * t ≤ 10 * correctCount (fun i => out x (tapes i)) (fun i => answer x (tapes i)) (label x) ∧
      |(yesCount (fun i => answer x (tapes i)) : ℝ) - t * q * expectation| ≤ (t : ℝ) / 20 := by
  classical
  let t := adviceTapeCount inputBits q
  let ε : ℝ := 1 / (20 * (q : ℝ))
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ : 0 < (q : ℝ) := by positivity
  have hε₀ : 0 ≤ ε := by positivity
  have hεsmall : ε ≤ 1 / 20 := by
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hε₁ : ε ≤ 1 := hεsmall.trans (by norm_num)
  let failure (tag : Input × Fin 3) (tapes : Fin t → Tape) : Prop :=
    if tag.2.val = 0 then
      ε * (t : ℝ) ≤ ∑ i : Fin t, (uniformMean (boundedScore label answer out tag.1) -
        boundedScore label answer out tag.1 (tapes i))
    else if tag.2.val = 1 then
      ε * (t : ℝ) ≤ ∑ i : Fin t, (yesScore answer tag.1 (tapes i) - uniformMean (yesScore answer tag.1))
    else
      ε * (t : ℝ) ≤ ∑ i : Fin t, (uniformMean (yesScore answer tag.1) - yesScore answer tag.1 (tapes i))
  have hbound (tag : Input × Fin 3) :
      (eventCount (Fin t → Tape) (failure tag) : ℝ) / Fintype.card (Fin t → Tape) ≤
        Real.exp (-(ε ^ 2 * t / 4)) := by
    have h₀ (x : Input) (s : Tape) : 0 ≤ boundedScore label answer out x s := by
      unfold boundedScore
      split <;> norm_num
    have h₁ (x : Input) (s : Tape) : boundedScore label answer out x s ≤ 1 := by
      unfold boundedScore
      split <;> norm_num
    by_cases htag : tag.2.val = 0
    · simp only [failure, htag, ite_true]
      exact uniform_mean_lower_tail _ (h₀ tag.1) (h₁ tag.1) t ε hε₀ hε₁
    · by_cases htag' : tag.2.val = 1
      · simp only [failure, htag', ite_true]
        exact uniform_mean_upper_tail _ (fun s => (yes_score_bounds answer tag.1 s).1)
          (fun s => (yes_score_bounds answer tag.1 s).2) t ε hε₀ hε₁
      · simp only [failure, htag, htag', ite_false]
        exact uniform_mean_lower_tail _ (fun s => (yes_score_bounds answer tag.1 s).1)
          (fun s => (yes_score_bounds answer tag.1 s).2) t ε hε₀ hε₁
  obtain ⟨tapes, hgood⟩ := avoids_all_events failure _ hbound (advice_exp_bound inputBits q hq hin)
  refine ⟨tapes, fun x => ?_,⟩
  have h0 := hgood (x, 0)
  have h1 := hgood (x, 1)
  have h2 := hgood (x, 2)
  simp [failure] at h0 h1 h2
  have h0' : (t : ℝ) * uniformMean (boundedScore label answer out x) -
        (correctCount (fun i => out x (tapes i)) (fun i => answer x (tapes i)) (label x) : ℝ) <
      ε * t := by simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, sum_bounded_scores] using h0
  have h1' : (yesCount (fun i => answer x (tapes i)) : ℝ) / q - (t : ℝ) * expectation < ε * t := by
    simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_yes_scores, hmean] using h1
  have h2' : (t : ℝ) * expectation - (yesCount (fun i => answer x (tapes i)) : ℝ) / q < ε * t := by
    simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_yes_scores, hmean] using h2
  constructor
  · have hh := mul_le_mul_of_nonneg_left (hcorrect x) (show (0 : ℝ) ≤ t by positivity)
    have he := mul_le_mul_of_nonneg_right hεsmall (show (0 : ℝ) ≤ t by positivity)
    exact_mod_cast (show 9 * (t : ℝ) ≤ 10 *
        (correctCount (fun i => out x (tapes i)) (fun i => answer x (tapes i)) (label x) : ℝ) by
      linarith only [hh, he, h0', show (0 : ℝ) ≤ t by positivity])
  · have hεq : ε * q = 1 / 20 := by dsimp [ε]; field_simp
    apply abs_le.mpr
    have hU := mul_lt_mul_of_pos_right h1' hq₀
    have hL := mul_lt_mul_of_pos_right h2' hq₀
    rw [sub_mul, div_mul_cancel₀ _ hq₀.ne', mul_right_comm ε, hεq] at hU hL
    exact ⟨by linarith only [hL], by linarith only [hU]⟩

private theorem correct_counts_complement {t q : Nat} (out : Fin t → (Fin q → Bool) → Bool)
    (answer : Fin t → Fin q → Bool) :
    correctCount out answer false + correctCount out answer true = t := by
  classical
  unfold correctCount
  rw [event_count_sum, event_count_sum, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _ : Fin t, (1 : Nat) := by
      apply Finset.sum_congr rfl
      intro i _
      cases out i (answer i) <;> simp
    _ = _ := by simp

/-- Fix one tape sequence and one lower YES threshold for all encoded inputs.
For either claimed output, a truthful mask meeting the threshold certifies
that output exactly when the claimed bit is correct. -/
theorem fixed_advice_certifies_both (inputBits q : Nat) (hq : 0 < q)
    (hin : Fintype.card Input ≤ 2 ^ inputBits)
    (label : Input → Bool) (answer : Input → Tape → Fin q → Bool)
    (out : Input → Tape → (Fin q → Bool) → Bool)
    (hmarginal : ∀ x y j, eventCount Tape (fun tape => answer x tape j = true) =
      eventCount Tape (fun tape => answer y tape j = true))
    (hcorrect : ∀ x, (99 / 100 : ℝ) ≤ uniformMean (boundedScore label answer out x)) :
    let t := adviceTapeCount inputBits q
    ∃ (tapes : Fin t → Tape) (threshold : Nat), ∀ x guess,
      (∃ checked : Fin t → Fin q → Bool,
        truthful (fun i => answer x (tapes i)) checked ∧ threshold ≤ yesCount checked ∧
          t < 2 * correctCount (fun i => out x (tapes i)) checked guess) ↔ guess = label x := by
  classical
  let t := adviceTapeCount inputBits q
  obtain ⟨expectation, hmean⟩ : ∃ e : ℝ, ∀ x, uniformMean (yesScore answer x) = e := by
    by_cases h : Nonempty Input
    · obtain ⟨x₀⟩ := h
      exact ⟨uniformMean (yesScore answer x₀), fun x => equal_answer_marginals_mean answer hmarginal x x₀⟩
    · exact ⟨0, fun x => (h ⟨x⟩).elim⟩
  obtain ⟨tapes, htapes⟩ := fixed_advice_tapes inputBits q hq hin label answer out expectation hmean hcorrect
  let threshold := ⌊(t : ℝ) * q * expectation - (t : ℝ) / 20⌋₊
  have ht : 4 ≤ t := by
    have hp : 0 < (inputBits + 1) * q ^ 2 := by positivity
    change 4 ≤ 4800 * (inputBits + 1) * q ^ 2
    rw [Nat.mul_assoc]
    omega
  refine ⟨tapes, threshold, fun x guess => ?_⟩
  let actual (i : Fin t) := answer x (tapes i)
  let decideOut (i : Fin t) := out x (tapes i)
  obtain ⟨hcorrects, hyes⟩ := htapes x
  change 9 * t ≤ 10 * correctCount decideOut actual (label x) at hcorrects
  change |(yesCount actual : ℝ) - (t : ℝ) * q * expectation| ≤ (t : ℝ) / 20 at hyes
  have hlower : (t : ℝ) * q * expectation - (t : ℝ) / 20 ≤ (yesCount actual : ℝ) := by
    linarith only [(abs_le.mp hyes).1]
  have hthreshold : threshold ≤ yesCount actual := Nat.floor_le_of_le hlower
  let missing := yesCount actual - threshold
  have hactual : yesCount actual = threshold + missing := by dsimp [missing]; omega
  have hmiss : 10 * missing ≤ t + 10 := by
    have hf : (t : ℝ) * q * expectation - (t : ℝ) / 20 < (threshold : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hm : (missing : ℝ) = (yesCount actual : ℝ) - (threshold : ℝ) := Nat.cast_sub hthreshold
    exact_mod_cast (show 10 * (missing : ℝ) ≤ (t : ℝ) + 10 by
      rw [hm]
      linarith only [(abs_le.mp hyes).2, hf])
  constructor
  · rintro ⟨checked, htruth, hlb, hwin⟩
    have hlabel : t < 2 * correctCount decideOut checked (label x) :=
      advice_preserves_majority actual checked htruth decideOut (label x) threshold missing ht
        hcorrects hlb hactual.le hmiss
    have hc := correct_counts_complement decideOut checked
    change t < 2 * correctCount decideOut checked guess at hwin
    generalize lab : label x = b at hlabel ⊢
    cases guess <;> cases b <;> simp_all <;> omega
  · rintro rfl
    refine ⟨actual, fun _ _ h => h, hthreshold, ?_⟩
    change t < 2 * correctCount decideOut actual (label x)
    omega

end NPOracle.BatchAdvice
