import Theoretical.Hierarchy.H2.H2AffineProbe
import Theoretical.Hierarchy.H2.H2LownessReplay
import Theoretical.Hierarchy.H2.H2LownessSelfRed
import Theoretical.Hierarchy.Toda.TodaBatchAdvice
import Theoretical.Hierarchy.Advice.UniformAdviceClock
import Theoretical.Hierarchy.Advice.UniformAdviceCorrect
import Theoretical.Hierarchy.Advice.UniformParityChallengeTime
import Theoretical.Machines.Core.FixedBatchAdvice
import Theoretical.Hierarchy.Field.AffineBatchAdvice
import Theoretical.Hierarchy.Advice.BatchSATCertificate

open scoped BigOperators

namespace NPOracle.H2Lowness

open Polynomial BitOracleTime BitOracleReplay BitEmit
  SATQueryCertificate RawSATBatch OracleDecision
  TodaExistential.Timed BitOracleCount BinaryResidue
  BatchAdvice FiniteConcentration LocalArithmetization
  RawParityWitnessVerifierTM
open BitQuerySubstitution (Returns TracedReturns)
open AdaptiveSATBlocks (readPair readTable)

section ParityAMLogAdvice

attribute [local irreducible] RawParityWitnessVerifierTM.parityCircuit RawParityWitnessVerifierTM.parityGateCircuit
  RawParityWitnessVerifierTM.parityConstraints RawParityWitnessVerifierTM.parityTailWidth
  LocalArithmetization.degreeBound

private noncomputable def sampleBits (A : PolynomialSATBatchDecision) (n : Nat) : Nat :=
  let h := selectedParityFieldWidth n
  let k := adviceTapeCount n (PaddedBatch.positions A n)
  k * (n * h + parityRepeats n h * A.coins.eval (PaddedBatch.limit n))

private noncomputable def tailBits (A : PolynomialSATBatchDecision) (n : Nat) : Nat :=
  adviceTapeCount n (PaddedBatch.positions A n) * PaddedBatch.positions A n

private theorem rowBits_eq (A : PolynomialSATBatchDecision) (n : Nat) :
    PaddedBatch.rowBits A n = sampleBits A n + tailBits A n := rfl

private theorem decode_unary_prefix (m tag : Nat) (h : tag ≤ m) :
    PaddedBatch.Decode.unary m (fun i : Fin m => decide (i.val < tag)) = ⟨tag, Nat.lt_succ_of_le h⟩ := by
  induction m generalizing tag with
  | zero =>
    cases tag with
    | zero => rfl
    | succ _ => omega
  | succ m ih =>
    cases tag with
    | zero =>
      simp only [PaddedBatch.Decode.unary, Nat.not_lt_zero, decide_false, Bool.false_eq_true, ↓reduceIte]
      rfl
    | succ t =>
      have htail : (Fin.tail fun i : Fin (m + 1) => decide (i.val < t + 1)) =
          fun i : Fin m => decide (i.val < t) := funext fun i => by simp [Fin.tail]
      simp only [PaddedBatch.Decode.unary, Fin.val_zero, Nat.zero_lt_succ, decide_true, ↓reduceIte,
        htail, ih t (by omega)]
      rfl

private noncomputable def sampleEquiv (A : PolynomialSATBatchDecision) (n : Nat) :
    Transcript (sampleBits A n) ≃
      (Fin (adviceTapeCount n (PaddedBatch.positions A n)) → PaddedBatch.Uniform.Sample A n) :=
  let h := selectedParityFieldWidth n
  let r := parityRepeats n h
  let s := A.coins.eval (PaddedBatch.limit n)
  let eDir : Transcript (n * h) ≃ PaddedBatch.Uniform.Dir n :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
      ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => (vectorCode h).symm))
  let eRnd : Transcript (r * s) ≃ PaddedBatch.Uniform.Random A n :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _)
  let ePair : Transcript (n * h + r * s) ≃ PaddedBatch.Uniform.Sample A n :=
    (finSumFinEquiv.arrowCongr (Equiv.refl Bool)).symm.trans
      ((Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.prodCongr eDir eRnd))
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
    ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => ePair))

private theorem combine_row_decode (A : PolynomialSATBatchDecision) (n : Nat)
    (r : Transcript (sampleBits A n)) (tag : Nat) (ht : tag ≤ tailBits A n)
    (row : Transcript (PaddedBatch.rowBits A n))
    (hrow : List.ofFn row = List.ofFn r ++ List.ofFn (fun i : Fin (tailBits A n) => decide (i.val < tag))) :
    PaddedBatch.Decode.row A n row = (sampleEquiv A n r, ⟨tag, Nat.lt_succ_of_le ht⟩) := by
  have h1 : (readPair (m := sampleBits A n) (n := tailBits A n) row).1 = r := by
    funext i
    have hget := congrArg (fun l : List Bool => l[i.val]?) hrow
    simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, List.getElem?_append_left (by simp : i.val < (List.ofFn r).length),
      show i.val < PaddedBatch.rowBits A n by rw [rowBits_eq]; omega] at hget
    exact Option.some.inj hget
  have h2 : (readPair (m := sampleBits A n) (n := tailBits A n) row).2 =
      fun i : Fin (tailBits A n) => decide (i.val < tag) := by
    funext i
    have hget := congrArg (fun l : List Bool => l[sampleBits A n + i.val]?) hrow
    simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte,
      List.getElem?_append_right (by simp : (List.ofFn r).length ≤ sampleBits A n + i.val),
      List.length_ofFn, Nat.add_sub_cancel_left,
      show sampleBits A n + i.val < PaddedBatch.rowBits A n by rw [rowBits_eq]; omega] at hget
    exact Option.some.inj hget
  unfold PaddedBatch.Decode.row PaddedBatch.Decode.pair
  change (PaddedBatch.Decode.rows _ _ (readPair (m := sampleBits A n) (n := tailBits A n) row).1,
    PaddedBatch.Decode.unary (tailBits A n) (readPair (m := sampleBits A n) (n := tailBits A n) row).2) = _
  rw [h1, h2, decode_unary_prefix (tailBits A n) tag ht]
  congr 1

private def slack (k : Nat) := k / 10 + 1

private theorem concentration_at_input {Input Ω : Type} [Fintype Input] [Fintype Ω] [Nonempty Ω]
    (inputBits q : Nat) (hq : 0 < q) (label : Input → Bool)
    (answer : Input → Ω → Fin q → Bool) (out : Input → Ω → (Fin q → Bool) → Bool)
    (hmarginal : ∀ x y j, eventCount Ω (fun s => answer x s j = true) =
      eventCount Ω (fun s => answer y s j = true))
    (hcorrect : ∀ x, (99 / 100 : ℝ) ≤ uniformMean (boundedScore label answer out x)) :
    let t := adviceTapeCount inputBits q
    ∃ threshold : Nat, threshold ≤ t * q ∧ ∀ x : Input,
      3 * eventCount (Fin t → Ω) (fun tapes => ¬ ∀ (j : Fin (t * q + 1)) (guess : Bool),
        Calibrated threshold (slack t) j.val (label x) guess
        (∃ checked : Fin t → Fin q → Bool,
          truthful (fun i => answer x (tapes i)) checked ∧ j.val ≤ yesCount checked ∧
            t < 2 * correctCount (fun i => out x (tapes i)) checked guess)) ≤
        Fintype.card (Fin t → Ω) := by
  classical
  intro t
  have hle_tq_and : ∃ e : ℝ, (∀ x, uniformMean (yesScore answer x) = e) ∧ e ≤ 1 := by
    by_cases h : Nonempty Input
    · obtain ⟨x₀⟩ := h
      have hys1 : ∀ s : Ω, yesScore answer x₀ s ≤ 1 := by
        intro s; unfold yesScore
        apply (div_le_iff₀ (by exact_mod_cast hq : (0 : ℝ) < q)).mpr
        rw [one_mul]
        exact_mod_cast (Finset.card_le_univ _ : eventCount (Fin q) _ ≤ Fintype.card (Fin q)).trans_eq (Fintype.card_fin q)
      refine ⟨uniformMean (yesScore answer x₀), fun x => equal_answer_marginals_mean answer hmarginal x x₀, ?_⟩
      unfold uniformMean
      calc _ ≤ ∑ s : Ω, uniformPrior Ω s * 1 :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hys1 s) (by simp [uniformPrior])
        _ = 1 := by simp [uniformPrior_total]
    · exact ⟨0, fun x => (h ⟨x⟩).elim, by norm_num⟩
  obtain ⟨expectation, hmean, hexp1⟩ := hle_tq_and
  let threshold := ⌊(t : ℝ) * q * expectation - (t : ℝ) / 20⌋₊
  have hle_tq : threshold ≤ t * q := by
    apply Nat.floor_le_of_le
    push_cast
    nlinarith [show (0 : ℝ) ≤ t * q by positivity, show (0 : ℝ) ≤ t by positivity]
  refine ⟨threshold, hle_tq, fun x => ?_⟩
  let ε : ℝ := 1 / (20 * (q : ℝ))
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hε0 : 0 ≤ ε := by positivity
  have hεsmall : ε ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hε1 : ε ≤ 1 := hεsmall.trans (by norm_num)
  have ht4 : 4800 ≤ t := by
    have : 0 < (inputBits + 1) * q ^ 2 := by positivity
    change 4800 ≤ 4800 * (inputBits + 1) * q ^ 2
    rw [Nat.mul_assoc]; omega
  let f0 (tapes : Fin t → Ω) : Prop :=
    ε * (t : ℝ) ≤ ∑ i : Fin t, (uniformMean (boundedScore label answer out x) -
      boundedScore label answer out x (tapes i))
  let f1 (tapes : Fin t → Ω) : Prop :=
    ε * (t : ℝ) ≤ ∑ i : Fin t, (yesScore answer x (tapes i) - uniformMean (yesScore answer x))
  let f2 (tapes : Fin t → Ω) : Prop :=
    ε * (t : ℝ) ≤ ∑ i : Fin t, (uniformMean (yesScore answer x) - yesScore answer x (tapes i))
  have hb0 (s : Ω) : 0 ≤ boundedScore label answer out x s := by unfold boundedScore; split <;> norm_num
  have hb1 (s : Ω) : boundedScore label answer out x s ≤ 1 := by unfold boundedScore; split <;> norm_num
  have hy0 (s : Ω) : 0 ≤ yesScore answer x s := by unfold yesScore; positivity
  have hy1 (s : Ω) : yesScore answer x s ≤ 1 := by
    unfold yesScore; apply (div_le_iff₀ hq0).mpr; rw [one_mul]
    exact_mod_cast (Finset.card_le_univ _ : eventCount (Fin q) _ ≤ Fintype.card (Fin q)).trans_eq (Fintype.card_fin q)
  have ht0 := uniform_mean_lower_tail _ hb0 hb1 t ε hε0 hε1
  have ht1 := uniform_mean_upper_tail _ hy0 hy1 t ε hε0 hε1
  have ht2 := uniform_mean_lower_tail _ hy0 hy1 t ε hε0 hε1
  have hexp_eq : -(ε ^ 2 * (t : ℝ) / 4) = -(3 * ((inputBits : ℝ) + 1)) := by
    have htv : (t : ℝ) = 4800 * ((inputBits : ℝ) + 1) * (q : ℝ) ^ 2 := by
      change ((4800 * (inputBits + 1) * q ^ 2 : Nat) : ℝ) = _; push_cast; rfl
    dsimp only [ε]; rw [htv]; field_simp; ring
  have hexp_le : Real.exp (-(ε ^ 2 * (t : ℝ) / 4)) ≤ 1 / 9 := by
    rw [hexp_eq]
    have h3 : -(3 * ((inputBits : ℝ) + 1)) ≤ -3 := by linarith [Nat.cast_nonneg (α := ℝ) inputBits]
    have hle : Real.exp (-(3 * ((inputBits : ℝ) + 1))) ≤ Real.exp (-3) := Real.exp_le_exp.mpr h3
    refine hle.trans ?_
    rw [Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
      have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
      simp [Finset.sum_range_succ, Nat.factorial] at hs
      linarith
    have he3 : (5 / 2 : ℝ) ^ 3 ≤ Real.exp 3 := by
      calc (5 / 2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he1 3
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hsub : ∀ tapes : Fin t → Ω,
      ¬ f0 tapes → ¬ f1 tapes → ¬ f2 tapes → ∀ (j : Fin (t * q + 1)) (guess : Bool),
        Calibrated threshold (slack t) j.val (label x) guess
        (∃ checked : Fin t → Fin q → Bool,
          truthful (fun i => answer x (tapes i)) checked ∧ j.val ≤ yesCount checked ∧
            t < 2 * correctCount (fun i => out x (tapes i)) checked guess) := by
    intro tapes h0 h1 h2 j guess
    have hsum_yes : (∑ i, yesScore answer x (tapes i)) =
        (yesCount (fun i => answer x (tapes i)) : ℝ) / q := by
      unfold yesScore yesCount eventCount
      simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum]
      congr 1
      apply congrArg (Nat.cast (R := ℝ))
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        by_cases h : answer x (tapes i) j = true <;> simp [h]
    have hsum_cor : (∑ i, boundedScore label answer out x (tapes i)) =
        (correctCount (fun i => out x (tapes i)) (fun i => answer x (tapes i)) (label x) : ℝ) := by
      unfold correctCount eventCount boundedScore
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => by by_cases h : out x (tapes i) (answer x (tapes i)) = label x <;> simp [h]
    have h0' : (t : ℝ) * uniformMean (boundedScore label answer out x) -
        (correctCount (fun i => out x (tapes i)) (fun i => answer x (tapes i)) (label x) : ℝ) < ε * t := by
      have := lt_of_not_ge h0
      simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hsum_cor] using this
    have h1' : (yesCount (fun i => answer x (tapes i)) : ℝ) / q - (t : ℝ) * expectation < ε * t := by
      have := lt_of_not_ge h1
      simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hsum_yes, hmean] using this
    have h2' : (t : ℝ) * expectation - (yesCount (fun i => answer x (tapes i)) : ℝ) / q < ε * t := by
      have := lt_of_not_ge h2
      simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hsum_yes, hmean] using this
    have hcor : 9 * t ≤ 10 * correctCount (fun i => out x (tapes i)) (fun i => answer x (tapes i)) (label x) := by
      have hh := mul_le_mul_of_nonneg_left (hcorrect x) (show (0 : ℝ) ≤ t by positivity)
      have he := mul_le_mul_of_nonneg_right hεsmall (show (0 : ℝ) ≤ t by positivity)
      have hR : (9 : ℝ) * (t : ℝ) ≤ 10 * (correctCount (fun i => out x (tapes i)) (fun i => answer x (tapes i)) (label x) : ℝ) := by
        linarith only [hh, he, h0']
      exact_mod_cast hR
    have hεq : ε * q = 1 / 20 := by dsimp only [ε]; field_simp
    have hU := mul_lt_mul_of_pos_right h1' hq0
    have hL := mul_lt_mul_of_pos_right h2' hq0
    rw [sub_mul, div_mul_cancel₀ _ hq0.ne', mul_right_comm ε, hεq] at hU hL
    have hth : threshold ≤ yesCount (fun i => answer x (tapes i)) := Nat.floor_le_of_le (by linarith only [hL])
    let miss := yesCount (fun i => answer x (tapes i)) - threshold
    have hact : yesCount (fun i => answer x (tapes i)) ≤ threshold + miss := by dsimp only [miss]; omega
    have hmiss : 10 * miss ≤ t + 10 := by
      have hf : (t : ℝ) * q * expectation - (t : ℝ) / 20 < (threshold : ℝ) + 1 := Nat.lt_floor_add_one _
      have hm : (miss : ℝ) = (yesCount (fun i => answer x (tapes i)) : ℝ) - (threshold : ℝ) := Nat.cast_sub hth
      exact_mod_cast (show 10 * (miss : ℝ) ≤ (t : ℝ) + 10 by rw [hm]; linarith only [hU, hf])
    unfold Calibrated slack
    refine ⟨?_, ?_, ?_⟩
    · rintro hj rfl
      exact ⟨fun i => answer x (tapes i), fun _ _ h => h, hj.trans hth, by omega⟩
    · rintro hj ⟨checked, htr, hlb, hwin⟩
      have budget := missing_yes_budget (fun i => answer x (tapes i)) checked htr
        (fun i => out x (tapes i)) (label x)
      have hlab : t < 2 * correctCount (fun i => out x (tapes i)) checked (label x) := by omega
      have hcompl : correctCount (fun i => out x (tapes i)) checked false +
          correctCount (fun i => out x (tapes i)) checked true = t := by
        unfold correctCount eventCount
        simp only [Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_add_distrib]
        calc _ = ∑ _i : Fin t, (1 : Nat) := Finset.sum_congr rfl fun i _ => by cases out x (tapes i) (checked i) <;> simp
          _ = _ := by simp
      generalize label x = lx at hlab ⊢
      cases guess <;> cases lx <;> (try rfl) <;> simp at hlab hwin ⊢ <;> omega
    · rintro ⟨checked, htr, hlb, _⟩
      have sub : yesCount checked ≤ yesCount (fun i => answer x (tapes i)) :=
        eventCount_mono fun p hp => htr p.1 p.2 hp
      omega
  let goodTapes (tapes : Fin t → Ω) : Prop := ∀ (j : Fin (t * q + 1)) (guess : Bool),
    Calibrated threshold (slack t) j.val (label x) guess
      (∃ checked : Fin t → Fin q → Bool,
      truthful (fun i => answer x (tapes i)) checked ∧ j.val ≤ yesCount checked ∧
        t < 2 * correctCount (fun i => out x (tapes i)) checked guess)
  have hunion : eventCount (Fin t → Ω) (fun tapes => ¬ goodTapes tapes) ≤
      eventCount (Fin t → Ω) f0 + eventCount (Fin t → Ω) f1 + eventCount (Fin t → Ω) f2 := by
    refine (eventCount_mono fun tapes ht => ?_ : eventCount _ (fun tapes => ¬ goodTapes tapes) ≤
        eventCount _ (fun s => f0 s ∨ f1 s ∨ f2 s)).trans ?_
    · by_contra hall
      push Not at hall
      exact ht (hsub tapes hall.1 hall.2.1 hall.2.2)
    simp only [eventCount, Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun s _ => by
      by_cases h0 : f0 s <;> by_cases h1 : f1 s <;> by_cases h2 : f2 s <;> simp [h0, h1, h2]
  have hcard0 : (0 : ℝ) < Fintype.card (Fin t → Ω) := by exact_mod_cast Fintype.card_pos
  have hc0 : (eventCount (Fin t → Ω) f0 : ℝ) ≤ (1 / 9 : ℝ) * Fintype.card (Fin t → Ω) :=
    (div_le_iff₀ hcard0).mp (ht0.trans hexp_le)
  have hc1 : (eventCount (Fin t → Ω) f1 : ℝ) ≤ (1 / 9 : ℝ) * Fintype.card (Fin t → Ω) :=
    (div_le_iff₀ hcard0).mp (ht1.trans hexp_le)
  have hc2 : (eventCount (Fin t → Ω) f2 : ℝ) ≤ (1 / 9 : ℝ) * Fintype.card (Fin t → Ω) :=
    (div_le_iff₀ hcard0).mp (ht2.trans hexp_le)
  have huR : (eventCount (Fin t → Ω) (fun tapes => ¬ goodTapes tapes) : ℝ) ≤
      (eventCount (Fin t → Ω) f0 : ℝ) + eventCount (Fin t → Ω) f1 + eventCount (Fin t → Ω) f2 := by
    exact_mod_cast hunion
  have h3 : (3 : ℝ) * (eventCount (Fin t → Ω) (fun tapes => ¬ goodTapes tapes) : ℝ) ≤
      (Fintype.card (Fin t → Ω) : ℝ) := by linarith only [huR, hc0, hc1, hc2]
  exact_mod_cast h3

set_option maxHeartbeats 1400000 in
/-- Parameterized two-sided `AM / O(log n)` verifier for `parityLanguage`:
the scalar threshold `adv n : Fin (B.eval n)` works for both claimed bits `b`,
with Arthur's coins public and Merlin sending only the SAT-assignment proof. -/
theorem parity_am_calibrated (h : InBPPNPBatch parityLanguage) :
    ∃ (B c p : Polynomial Nat) (V : Generator) (adv : ∀ n, Fin (B.eval n)) (margin : Nat → Nat),
      Counts (id : List Bool → List Bool) (fun w => margin w.length) ∧
      (∀ (w : List Bool) (b : Bool) (r : Transcript (c.eval w.length))
        (y : Transcript (p.eval w.length)) (i j : Nat), i ≤ j →
        V.generate (frame w (frame (ThresholdEncoding.unary j)
          (b :: frame (List.ofFn r) (List.ofFn y)))) = [true] →
        V.generate (frame w (frame (ThresholdEncoding.unary i)
          (b :: frame (List.ofFn r) (List.ofFn y)))) = [true]) ∧
      ∀ w : List Bool,
        3 * eventCount (Transcript (c.eval w.length)) (fun r => ¬ ∀ (t : Nat) (b : Bool),
          Calibrated (adv w.length).val (margin w.length) t (characteristic parityLanguage w) b
            (∃ y : Transcript (p.eval w.length), V.generate (frame w (frame (ThresholdEncoding.unary t)
              (b :: frame (List.ofFn r) (List.ofFn y)))) = [true])) ≤
          Fintype.card (Transcript (c.eval w.length)) := by
  obtain ⟨A, hA, _⟩ := PaddedBatch.parity_advice h
  let idn := (Writes.input (id : List Bool → List Bool)).length
  have hk0 := PaddedBatch.copies_writer A idn
  have hp0 := PaddedBatch.positions_writer A idn
  have hu0 := PaddedBatch.limit_writer idn
  have hr0 := PaddedBatch.repeats_writer idn
  have hh0 := (UniformLine.parameters idn).1
  have hsb0 : Counts (id : List Bool → List Bool) (fun w => sampleBits A w.length) :=
    hk0.mul ((idn.mul hh0).add (hr0.mul (hu0.eval A.coins)))
  have htb0 : Counts (id : List Bool → List Bool) (fun w => tailBits A w.length) := hk0.mul hp0
  have hev0 := (PaddedBatch.advice_size_writer A idn).2
  obtain ⟨B, hB⟩ := unary_bound (f := fun n => tailBits A n + 1) (htb0.add (Counts.constant _ 1))
  obtain ⟨c, hc⟩ := unary_bound (f := sampleBits A) hsb0
  obtain ⟨p, hp⟩ := unary_bound (f := PaddedBatch.evidenceBits A) hev0
  let mkRow (n : Nat) (r : Transcript (c.eval n)) (tag : Nat) : Transcript (PaddedBatch.rowBits A n) :=
    fun i =>
      if hi : i.val < sampleBits A n then padCoinPrefix (hc n) r ⟨i.val, hi⟩
      else decide (i.val - sampleBits A n < tag)
  let Dom := Σ w : List Bool, Nat × Bool × Transcript (c.eval w.length) × Transcript (p.eval w.length)
  let src (z : Dom) := frame z.1 (frame (ThresholdEncoding.unary z.2.1)
    (z.2.2.1 :: frame (List.ofFn z.2.2.2.1) (List.ofFn z.2.2.2.2)))
  obtain ⟨hw, r1⟩ := read_frame (s := src) (w := Sigma.fst)
    (r := fun z => frame (ThresholdEncoding.unary z.2.1)
      (z.2.2.1 :: frame (List.ofFn z.2.2.2.1) (List.ofFn z.2.2.2.2))) (Writes.input src)
  obtain ⟨htag_u, r2⟩ := read_frame (s := src) (w := fun z => ThresholdEncoding.unary z.2.1)
    (r := fun z => z.2.2.1 :: frame (List.ofFn z.2.2.2.1) (List.ofFn z.2.2.2.2)) r1
  have htag : Counts src (fun z => z.2.1) :=
    htag_u.ones.same fun z => by
      have := first_ones z.2.1 []
      simp only [List.append_nil] at this
      change (indexOnes.apply false (ThresholdEncoding.unary z.2.1)).length = z.2.1
      rw [this, List.length_replicate]
  have hb := r2.head
  obtain ⟨hr, hev⟩ := read_frame (s := src) (w := fun z => List.ofFn z.2.2.2.1)
    (r := fun z => List.ofFn z.2.2.2.2) (r2.drop (Counts.constant _ 1))
  have hn := hw.length
  have hk := PaddedBatch.copies_writer A hn
  have hpos := PaddedBatch.positions_writer A hn
  have hsb : Counts src (fun z => sampleBits A z.1.length) :=
    hk.mul ((hn.mul (UniformLine.parameters hn).1).add
      ((PaddedBatch.repeats_writer hn).mul ((PaddedBatch.limit_writer hn).eval A.coins)))
  have htb : Counts src (fun z => tailBits A z.1.length) := hk.mul hpos
  have hevs := (PaddedBatch.advice_size_writer A hn).2
  have hrb := (PaddedBatch.advice_size_writer A hn).1
  have hrp := prefix_writer hsb (fun z => hc z.1.length) (fun z => z.2.2.2.1) hr
  have hevp := prefix_writer hevs (fun z => hp z.1.length) (fun z => z.2.2.2.2) hev
  have htail_w : Writes src (fun z => List.ofFn fun i : Fin (tailBits A z.1.length) => decide (i.val < z.2.1)) :=
    Writes.digits htb _ ((Counts.column src _).lt (htag.row _))
  have hrow_w : Writes src (fun z => List.ofFn (mkRow z.1.length z.2.2.2.1 z.2.1)) := by
    refine (hrp.append htail_w).eq fun z => ?_
    apply List.ext_getElem
    · simp only [List.length_append, List.length_ofFn, ← rowBits_eq]
    · intro i hi _
      simp only [List.getElem_ofFn, mkRow]
      by_cases hlt : i < sampleBits A z.1.length
      · rw [dite_eq_left_of_eq_true (eq_true hlt), List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
      · rw [dite_eq_right_of_eq_false (eq_false hlt), List.getElem_append_right (by simp; omega)]
        simp only [List.length_ofFn, List.getElem_ofFn]
  have hx_w : Writes src (fun z => List.ofFn z.1.get) := hw.eq fun z => (List.ofFn_get z.1).symm
  have hver := PaddedBatch.Uniform.verify_writer A hn (fun z => z.1.get) hx_w
    (fun z => mkRow z.1.length z.2.2.2.1 z.2.1) hrow_w hb
    (fun z => padCoinPrefix (hp z.1.length) z.2.2.2.2) hevp
  obtain ⟨V, hV⟩ := (htag.le htb).and hver
  let margin := fun n => slack (adviceTapeCount n (PaddedBatch.positions A n))
  have hex_adv (n : Nat) : ∃ th : Fin (tailBits A n + 1), ∀ x : Transcript n,
      3 * eventCount (Transcript (sampleBits A n)) (fun r => ¬ ∀ (j : Fin (tailBits A n + 1)) (b : Bool),
        Calibrated th.val (margin n) j.val (wordCircuitParity (List.ofFn x)) b
          (∃ ev, PaddedBatch.Uniform.check A n x (sampleEquiv A n r, j) b ev = true)) ≤
          Fintype.card (Transcript (sampleBits A n)) := by
    classical
    let h := selectedParityFieldWidth n
    let N := PaddedBatch.limit n
    let d := LocalArithmetization.degreeBound (RawParityWitnessVerifierTM.parityConstraints n)
    let k := adviceTapeCount n (PaddedBatch.positions A n)
    let T := ParityRepeatTape n h (A.coins.eval N)
    obtain ⟨m, hm, hirr, hnodes, hnz⟩ := selected_parity_field n
    have hmeq : UniformLine.modulus n = m := by
      have := Option.some.inj (hm.symm.trans (UniformLine.found n))
      exact this.symm
    subst hmeq
    let : Fact (Irreducible (BinaryIrreducible.monicCandidate h (UniformLine.modulus n))) := ⟨hirr⟩
    let : DecidableEq (Residue (UniformLine.modulus n)) := Classical.decEq _
    obtain ⟨e, coords, he, hspec⟩ := quotient_coordinates_exist (UniformLine.modulus n)
    let : Fintype (Residue (UniformLine.modulus n)) := Fintype.ofEquiv _ e
    have hh : 0 < h := by
      dsimp only [h]; rw [selectedParityFieldWidth]; exact BinarySumCheckField.width_pos _ _
    let nodes := e ∘ selectedParityNodes n
    let sim := PaddedBatch.amplified A N n h
    let queries := fun (_ : Fin (d + 1)) => pointSATQueries n (UniformLine.modulus n) e sim
    let respond := fun (_ : Fin (d + 1)) => pointSATResponse n (UniformLine.modulus n) e sim
    let readBit (v : Residue (UniformLine.modulus n)) : Bool := decide (v = 1)
    let Ω := (Fin n → Residue (UniformLine.modulus n)) × T
    let q := PaddedBatch.positions A n
    have hq_pos : 0 < q := by
      change 0 < (d + 1) * (h * (parityRepeats n h * PaddedBatch.slots A N))
      unfold parityRepeats amplificationCopies parityErrorDenominator PaddedBatch.slots
      positivity
    let label (x : Transcript n) := readBit (inputValue (RawParityWitnessVerifierTM.parityConstraints n)
      (RawParityWitnessVerifierTM.parityTailWidth n) (fun i => bit (x i)))
    let answer (x : Transcript n) (s : Ω) (slot : Fin q) :=
      circuitSATBit (affineBatchQueries nodes queries (fun i => bit (x i)) s slot)
    let out (x : Transcript n) (s : Ω) :=
      affineBatchOut nodes respond readBit (fun i => bit (x i)) s
    have hmarg : ∀ x y slot, eventCount Ω (fun s => answer x s slot = true) =
        eventCount Ω (fun s => answer y s slot = true) := fun x y slot =>
      affine_batch_slot_marginal nodes (fun j => by rw [show nodes j = quotientValue _ _ from he _]; exact hnz j)
        queries (fun i => bit (x i)) (fun i => bit (y i)) slot (fun c => circuitSATBit c = true)
    have hcor : ∀ x : Transcript n, (99 / 100 : ℝ) ≤ uniformMean (boundedScore label answer out x) := by
      intro x
      let errors := Fintype.card T / parityErrorDenominator n h
      have hfits : 100 * (d + 1) * (h * errors) ≤ Fintype.card T := by
        have eq : 100 * (d + 1) * (h * errors) = errors * parityErrorDenominator n h := by
          unfold parityErrorDenominator d; ac_rfl
        rw [eq]; exact Nat.div_mul_le_self _ _
      have herr_pt : ∀ j (u : Fin n → Residue (UniformLine.modulus n)),
          eventCount T (fun tape => respond j u tape (fun pos => circuitSATBit (queries j u tape pos)) ≠
            inputValue (RawParityWitnessVerifierTM.parityConstraints n) (RawParityWitnessVerifierTM.parityTailWidth n) u) ≤
            h * errors := fun _ u =>
        point_sat_response_error_local n (UniformLine.modulus n) hh e he coords hspec sim errors u
          (fun i => PaddedBatch.amplified_error A hA n h hh _
            (parity_coordinate_word_bound n (UniformLine.modulus n) hh e he coords hspec _ i))
      have herr := affine_reconstruction_error (RawParityWitnessVerifierTM.parityConstraints n)
        (RawParityWitnessVerifierTM.parityTailWidth n) nodes (e.injective.comp hnodes)
        (fun j => by rw [show nodes j = quotientValue _ _ from he _]; exact hnz j)
        (fun j u tape => respond j u tape (fun pos => circuitSATBit (queries j u tape pos)))
        (h * errors) herr_pt (fun i => bit (x i))
      have herr' : eventCount Ω (fun s => out x s (answer x s) ≠ label x) ≤
          (d + 1) * Fintype.card (Fin n → Residue (UniformLine.modulus n)) * (h * errors) :=
        (eventCount_mono fun s hb hval => hb ((affine_batch_true_answers nodes queries respond readBit
          circuitSATBit (fun i => bit (x i)) s).trans (congrArg readBit hval))).trans herr
      have hscaled : 100 * eventCount Ω (fun s => out x s (answer x s) ≠ label x) ≤ Fintype.card Ω := by
        refine (Nat.mul_le_mul_left _ herr').trans ?_
        rw [Fintype.card_prod]
        calc _ = Fintype.card (Fin n → Residue (UniformLine.modulus n)) * (100 * (d + 1) * (h * errors)) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hfits
      have hposΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos (α := Ω)
      have hprob : (eventCount Ω (fun s => out x s (answer x s) ≠ label x) : ℝ) / Fintype.card Ω ≤ 1 / 100 := by
        apply (div_le_iff₀ hposΩ).mpr
        have : 100 * (eventCount Ω (fun s => out x s (answer x s) ≠ label x) : ℝ) ≤ Fintype.card Ω := by
          exact_mod_cast hscaled
        linarith
      have hmean_eq : uniformMean (boundedScore label answer out x) =
          1 - (eventCount Ω (fun s => out x s (answer x s) ≠ label x) : ℝ) / Fintype.card Ω := by
        rw [← uniformPrior_event]
        unfold uniformMean boundedScore
        have hs (s : Ω) : (if out x s (answer x s) = label x then (1 : ℝ) else 0) =
            1 - (if out x s (answer x s) ≠ label x then 1 else 0) := by
          by_cases h : out x s (answer x s) = label x <;> simp [h]
        simp_rw [hs, mul_sub, mul_one, Finset.sum_sub_distrib, uniformPrior_total]
        congr 1; exact Finset.sum_congr rfl fun s _ => by by_cases h : out x s (answer x s) = label x <;> simp [h]
      rw [hmean_eq]; linarith
    obtain ⟨th, hth_le, hconc⟩ := concentration_at_input n q hq_pos label answer out hmarg hcor
    refine ⟨⟨th, Nat.lt_succ_of_le hth_le⟩, fun x => ?_⟩
    let eS : PaddedBatch.Uniform.Sample A n ≃ Ω :=
      Equiv.prodCongr (Equiv.piCongrRight fun _ => e) (Equiv.refl T)
    let eAll : Transcript (sampleBits A n) ≃ (Fin k → Ω) :=
      (sampleEquiv A n).trans (Equiv.piCongrRight fun _ => eS)
    have hlab : label x = wordCircuitParity (List.ofFn x) := by
      let : CharP (Residue (UniformLine.modulus n)) 2 :=
        ((AdjoinRoot.of (BinaryIrreducible.monicCandidate _ (UniformLine.modulus n))).charP_iff_charP 2).mp inferInstance
      have haux : ∀ (F : Type) [Field F] [CharP F 2] (w : List Bool) (k : Nat) (hw : w.length = k),
          inputValue (RawParityWitnessVerifierTM.parityConstraints k)
            (RawParityWitnessVerifierTM.parityTailWidth k)
            (fun i => bit (R := F) (w.get (i.cast hw.symm))) =
            bit (R := F) (wordCircuitParity w) := by
        rintro F _ _ w _ rfl
        have h0 := fixed_topology_parity_extension (F := F) w
        unfold inputValue
        rw [List.ofFn_get] at h0
        simp only [Fin.cast_refl, id_eq]
        rw [show (List.ofFn fun i : Fin w.length => bit (R := F) (w.get i)) =
          w.map (bit (R := F)) from List.ext_getElem (by simp) (fun i hi _ => by simp)]
        simpa only [RawParityWitnessVerifierTM.parityConstraints, RawParityWitnessVerifierTM.parityTailWidth] using h0
      have hev : inputValue (RawParityWitnessVerifierTM.parityConstraints n)
          (RawParityWitnessVerifierTM.parityTailWidth n)
          (fun i => bit (R := Residue (UniformLine.modulus n)) (x i)) =
          bit (R := Residue (UniformLine.modulus n)) (wordCircuitParity (List.ofFn x)) := by
        simpa using haux (Residue (UniformLine.modulus n)) (List.ofFn x) n List.length_ofFn
      unfold label readBit
      rw [hev]; cases wordCircuitParity (List.ofFn x) <;> simp [bit]
    let badT (tapes : Fin k → Ω) : Prop := ¬ ∀ (j : Fin (k * q + 1)) (guess : Bool),
      Calibrated th (slack k) j.val (label x) guess
        (∃ checked : Fin k → Fin q → Bool,
          truthful (fun i => answer x (tapes i)) checked ∧ j.val ≤ yesCount checked ∧
            k < 2 * correctCount (fun i => out x (tapes i)) checked guess)
    have hreidx : eventCount (Transcript (sampleBits A n)) (fun r => badT (eAll r)) =
        eventCount (Fin k → Ω) badT := by
      rw [eventCount_card, eventCount_card, Nat.card_congr (eAll.subtypeEquivOfSubtype (p := badT))]
    have hmono : eventCount (Transcript (sampleBits A n)) (fun r =>
        ¬ ∀ (j : Fin (tailBits A n + 1)) (b : Bool),
        Calibrated th (margin n) j.val (wordCircuitParity (List.ofFn x)) b
          (∃ ev, PaddedBatch.Uniform.check A n x (sampleEquiv A n r, j) b ev = true)) ≤
        eventCount (Transcript (sampleBits A n)) (fun r => badT (eAll r)) := by
      refine eventCount_mono fun r hr hgood => hr fun j b => ?_
      have hiff := hgood j b
      rw [hlab] at hiff
      refine (congrArg (Calibrated th (margin n) j.val (wordCircuitParity (List.ofFn x)) b)
        (propext ?_)).mpr hiff
      refine (exists_congr fun ev => by
        rw [← PaddedBatch.Uniform.agrees A n e he x (sampleEquiv A n r, j) b ev]).trans ?_
      dsimp only [PaddedBatch.checkRow]
      rw [show (∃ ev : PaddedBatch.Evidence A n, _) ↔ _ from Prod.exists]
      refine exists_congr fun mask => (check_sat_certificate_iff _ _ _ _ mask).trans ?_
      refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
      have harg (f g : Fin k → Transcript q → Bool) (h : ∀ j bits, f j bits = g j bits) :
          k < 2 * correctCount f mask b ↔ k < 2 * correctCount g mask b := by
        rw [show f = g from funext fun j => funext (h j)]
      refine harg _ _ fun j bits => Bool.eq_iff_iff.mpr ?_
      dsimp only [out, affineBatchOut, readBit]
      rw [decide_eq_true_eq, decide_eq_true_eq]
      exact Eq.to_iff (congrArg (· = 1) (by
        simp only [nodes, respond, sim, eAll, eS, Equiv.trans_apply, Equiv.piCongrRight_apply,
          Function.comp_def]; rfl))
    rw [Fintype.card_congr eAll]
    exact (Nat.mul_le_mul_left 3 (hmono.trans_eq hreidx)).trans (hconc x)
  choose adv_th hadv_ok using hex_adv
  let adv_val (n : Nat) := (adv_th n).val
  have hadv_le (n : Nat) : adv_val n ≤ tailBits A n := Nat.lt_succ_iff.mp (adv_th n).isLt
  let adv (n : Nat) : Fin (B.eval n) := ⟨adv_val n, (Nat.lt_succ_of_le (hadv_le n)).trans_le (hB n)⟩
  have dec (w : List Bool) (r : Transcript (c.eval w.length)) (t : Nat)
      (ht : t ≤ tailBits A w.length) :
      PaddedBatch.Decode.row A w.length (mkRow w.length r t) =
        (sampleEquiv A w.length (padCoinPrefix (hc w.length) r), ⟨t, Nat.lt_succ_of_le ht⟩) := by
    exact combine_row_decode A w.length (padCoinPrefix (hc w.length) r) t
      ht (mkRow w.length r t) (by
        apply List.ext_getElem
        · simp only [List.length_append, List.length_ofFn, ← rowBits_eq]
        · intro i hi _
          simp only [List.getElem_ofFn, mkRow]
          by_cases hlt : i < sampleBits A w.length
          · rw [dite_eq_left_of_eq_true (eq_true hlt), List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
          · rw [dite_eq_right_of_eq_false (eq_false hlt), List.getElem_append_right (by simp; omega)]
            simp only [List.length_ofFn, List.getElem_ofFn])
  refine ⟨B, c, p, V, adv, margin,
    (hk0.div (Counts.constant _ 10)).add (Counts.constant _ 1), ?_, fun w => ?_⟩
  · intro w b r y i j hij hj
    have eq (t : Nat) := hV ⟨w, t, b, r, y⟩
    have ej := eq j
    have ei := eq i
    simp only [src] at ej ei
    rw [ej, List.cons.injEq] at hj
    rw [ei, List.cons.injEq]
    have hj' := hj.1
    rw [Bool.and_eq_true] at hj'
    have fit := of_decide_eq_true hj'.1
    refine ⟨?_, rfl⟩
    rw [Bool.and_eq_true]
    refine ⟨decide_eq_true (hij.trans fit), ?_⟩
    have hjv := hj'.2
    simp only [PaddedBatch.Uniform.verifyBits, dec w r j fit, dec w r i (hij.trans fit),
      PaddedBatch.Uniform.check, checkSATCertificates, Bool.and_eq_true, decide_eq_true_eq] at hjv ⊢
    exact ⟨⟨hjv.1.1, hij.trans hjv.1.2⟩, hjv.2⟩
  have hchar : characteristic parityLanguage w = wordCircuitParity w :=
    Bool.eq_iff_iff.mpr (@decide_eq_true_iff (parityLanguage w) (Classical.propDecidable _))
  have hbound := RandomQuery.prefix_bound (hc w.length) _ 3 (hadv_ok w.length w.get)
  refine (Nat.mul_le_mul_left 3 (eventCount_mono fun r hr good => hr fun t b => ?_)).trans hbound
  have eq (y : Transcript (p.eval w.length)) := hV ⟨w, t, b, r, y⟩
  simp only [src] at eq
  by_cases fit : t ≤ tailBits A w.length
  · let j : Fin (tailBits A w.length + 1) := ⟨t, Nat.lt_succ_of_le fit⟩
    have ok := good j b
    rw [List.ofFn_get, ← hchar] at ok
    refine (congrArg (Calibrated (adv w.length).val (margin w.length) t
      (characteristic parityLanguage w) b) (propext ?_)).mpr ok
    simp only [fit, decide_true, Bool.true_and, PaddedBatch.Uniform.verifyBits, dec w r t fit] at eq
    constructor
    · rintro ⟨y, hy⟩
      rw [eq y, List.cons.injEq] at hy
      exact ⟨_, hy.1⟩
    · rintro ⟨ev, hev⟩
      obtain ⟨ev', rfl⟩ := PaddedBatch.Decode.evidence_onto A w.length ev
      obtain ⟨y, rfl⟩ := prefix_onto (hp w.length) ev'
      exact ⟨y, (eq y).trans (congrArg (fun a => [a]) hev)⟩
  · simp only [fit, decide_false, Bool.false_and] at eq
    have impossible : ¬ ∃ y : Transcript (p.eval w.length), V.generate
        (frame w (frame (ThresholdEncoding.unary t) (b :: frame (List.ofFn r) (List.ofFn y)))) = [true] := by
      rintro ⟨y, hy⟩
      rw [eq y] at hy
      cases hy
    exact ⟨fun le => (fit (le.trans (hadv_le w.length))).elim,
      fun _ a => (impossible a).elim, fun a => (impossible a).elim⟩

theorem parity_am_monotone (h : InBPPNPBatch parityLanguage) :
    ∃ (B c p : Polynomial Nat) (V : Generator) (adv : ∀ n, Fin (B.eval n)),
      (∀ (w : List Bool) (b : Bool) (r : Transcript (c.eval w.length))
        (y : Transcript (p.eval w.length)) (i j : Nat), i ≤ j →
        V.generate (frame w (frame (ThresholdEncoding.unary j)
          (b :: frame (List.ofFn r) (List.ofFn y)))) = [true] →
        V.generate (frame w (frame (ThresholdEncoding.unary i)
          (b :: frame (List.ofFn r) (List.ofFn y)))) = [true]) ∧
      ∀ (w : List Bool) (b : Bool),
        let acc := fun r : Transcript (c.eval w.length) =>
          ∃ y : Transcript (p.eval w.length),
            V.generate (frame w (frame (ThresholdEncoding.unary (adv w.length).val)
              (b :: frame (List.ofFn r) (List.ofFn y)))) = [true]
        (b = characteristic parityLanguage w →
          3 * eventCount (Transcript (c.eval w.length)) (fun r => ¬ acc r) ≤
            Fintype.card (Transcript (c.eval w.length))) ∧
        (b ≠ characteristic parityLanguage w →
          3 * eventCount (Transcript (c.eval w.length)) acc ≤
            Fintype.card (Transcript (c.eval w.length))) := by
  obtain ⟨B, c, p, V, adv, margin, _, weak, good⟩ := parity_am_calibrated h
  refine ⟨B, c, p, V, adv, weak, fun w b => ?_⟩
  constructor
  · intro hb
    exact (Nat.mul_le_mul_left 3 (eventCount_mono fun r hr ok =>
      hr ((ok _ b).1 le_rfl hb))).trans (good w)
  · intro hb
    refine (Nat.mul_le_mul_left 3 (eventCount_mono fun r hr ok => ?_)).trans (good w)
    exact hb ((ok _ b).2.1 (Nat.sub_le _ _) hr)

theorem parity_am_log_advice_both (h : InBPPNPBatch parityLanguage) :
    ∃ (B c p : Polynomial Nat) (V : Generator) (adv : ∀ n, Fin (B.eval n)),
      ∀ (w : List Bool) (b : Bool),
        let acc := fun r : Transcript (c.eval w.length) =>
          ∃ y : Transcript (p.eval w.length),
            V.generate (frame w (frame (ThresholdEncoding.unary (adv w.length).val)
              (b :: frame (List.ofFn r) (List.ofFn y)))) = [true]
        (b = characteristic parityLanguage w →
          3 * eventCount (Transcript (c.eval w.length)) (fun r => ¬ acc r) ≤
            Fintype.card (Transcript (c.eval w.length))) ∧
        (b ≠ characteristic parityLanguage w →
          3 * eventCount (Transcript (c.eval w.length)) acc ≤
            Fintype.card (Transcript (c.eval w.length))) := by
  obtain ⟨B, c, p, V, adv, _, ok⟩ := parity_am_monotone h
  exact ⟨B, c, p, V, adv, ok⟩

private theorem fgm_mono {c p : Nat} {f g : Transcript c → Transcript p → Bool}
    (h : ∀ r y, f r y = true → g r y = true)
    (r : Transcript (fgmCoins c)) (y : Transcript (fgmProof c p))
    (hf : fgmTest c p f r y = true) : fgmTest c p g r y = true := by
  unfold fgmTest at hf ⊢
  apply List.all_eq_true.mpr
  intro b hb
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
  have hfi := List.all_eq_true.mp hf _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  simp only [id_eq, decide_eq_true_eq] at hfi ⊢
  obtain ⟨j, hj⟩ := hfi
  refine ⟨j, lt_of_lt_of_le hj (Finset.sum_le_sum fun l _ => ?_)⟩
  split
  · rename_i yes
    simp only [h _ _ yes, ↓reduceIte, le_refl]
  · exact Nat.zero_le _

/-- Unconditional consequence of single-batch parity: `parityLanguage` lies in
`(AM ∩ coAM) / O(log n)` (keeping affine-line and batch coins public, and
storing only the scalar YES-count threshold as `O(log n)` advice). -/
theorem parity_in_am_log_advice (h : InBPPNPBatch parityLanguage) :
    InAMInterCoAMLogAdvice parityLanguage := by
  obtain ⟨B, c, p, V, adv, hV⟩ := parity_am_log_advice_both h
  have mk (b : Bool) : ∃ W : Generator, ∀ (w : List Bool) (tag : Nat)
      (r : Transcript (c.eval w.length)) (y : Transcript (p.eval w.length)),
      W.generate (frame w (frame (ThresholdEncoding.unary tag) (frame (List.ofFn r) (List.ofFn y)))) =
        V.generate (frame w (frame (ThresholdEncoding.unary tag) (b :: frame (List.ofFn r) (List.ofFn y)))) := by
    let Dom := List Bool × List Bool × List Bool
    let src (z : Dom) := frame z.1 (frame z.2.1 z.2.2)
    obtain ⟨hw, r1⟩ := read_frame (s := src) (w := fun z => z.1)
      (r := fun z => frame z.2.1 z.2.2) (Writes.input src)
    obtain ⟨ht, hry⟩ := read_frame (s := src) (w := fun z => z.2.1) (r := fun z => z.2.2) r1
    obtain ⟨W, hW⟩ := (hw.pair (ht.pair ((Writes.fixed _ [b]).append hry))).map (g := V.generate) ⟨V, rfl⟩
    exact ⟨W, fun w tag r y => hW (w, ThresholdEncoding.unary tag, frame (List.ofFn r) (List.ofFn y))⟩
  obtain ⟨W₁, hW₁⟩ := mk true
  obtain ⟨W₀, hW₀⟩ := mk false
  refine ⟨⟨B, c, p, W₁, adv, fun w => ?_⟩, ⟨B, c, p, W₀, adv, fun w => ?_⟩⟩
  · have ⟨h1Y, h1N⟩ := hV w true
    refine ⟨fun hw => ?_, fun hnw => ?_⟩
    · refine (Nat.mul_le_mul_left 3 (eventCount_mono fun r hnr ⟨y, hy⟩ => hnr ⟨y, (hW₁ w _ r y).trans hy⟩)).trans
        (h1Y ((@decide_eq_true _ (Classical.propDecidable _) hw).symm))
    · refine (Nat.mul_le_mul_left 3 (eventCount_mono fun r ⟨y, hy⟩ => ⟨y, (hW₁ w _ r y).symm.trans hy⟩)).trans
        (h1N (by simp [characteristic, hnw]))
  · have ⟨h0Y, h0N⟩ := hV w false
    refine ⟨fun hnw => ?_, fun hnnw => ?_⟩
    · refine (Nat.mul_le_mul_left 3 (eventCount_mono fun r hnr ⟨y, hy⟩ => hnr ⟨y, (hW₀ w _ r y).trans hy⟩)).trans
        (h0Y (by simp [characteristic, hnw]))
    · refine (Nat.mul_le_mul_left 3 (eventCount_mono fun r ⟨y, hy⟩ => ⟨y, (hW₀ w _ r y).symm.trans hy⟩)).trans
        (h0N (by simp [characteristic, not_not.mp hnnw]))

end ParityAMLogAdvice

section PHThetaThree

attribute [local irreducible] fgmK fgmD fgmT fgmR fgmCoins fgmProof

private def checkTrace {pw : Nat} (M : Machine)
    (chk : List Bool → Bool → Transcript pw → Bool)
    (T : Nat) (input : List Bool) (ans : Transcript T) (proofs : Transcript (T * pw)) : Bool :=
  (List.ofFn fun j : Fin T =>
    let cfg := replay M input ((List.ofFn ans).take j.val)
    !(M.queryAt cfg).isSome || chk (query M cfg) (ans j) (readTable proofs j)).all id

private theorem checkTrace_iff {pw : Nat} {M : Machine}
    {chk : List Bool → Bool → Transcript pw → Bool}
    {T : Nat} {input : List Bool} {ans : Transcript T} {proofs : Transcript (T * pw)} :
    checkTrace M chk T input ans proofs = true ↔
      ∀ j : Fin T,
        let cfg := replay M input ((List.ofFn ans).take j.val)
        (M.queryAt cfg).isSome = true → chk (query M cfg) (ans j) (readTable proofs j) = true := by
  simp only [checkTrace, List.all_eq_true, List.mem_ofFn, id_eq]
  constructor
  · intro h j hj; simpa only [hj, Bool.not_true, Bool.false_or] using h _ ⟨j, rfl⟩
  · rintro h _ ⟨j, rfl⟩
    cases e : (M.queryAt (replay M input ((List.ofFn ans).take j.val))).isSome
    · simp
    · simpa using h j e

private theorem checkTrace_agrees {pw : Nat} {M : Machine} {A : List Bool → Bool}
    {chk : List Bool → Bool → Transcript pw → Bool}
    {T k : Nat} {input : List Bool} {d : M.base.Cfg} {qs : List (List Bool)}
    {ans : Transcript T} {proofs : Transcript (T * pw)}
    (tr : Trace (M.step A) M.queryAt (initial M input) d k qs) (hk : k ≤ T) (stop : d.l = none)
    (sound : ∀ q b y, chk q b y = true → b = A q)
    (cert : checkTrace M chk T input ans proofs = true) :
    replay M input (List.ofFn ans) = d := by
  have hcert := checkTrace_iff.mp cert
  have haux : ∀ {c e : M.base.Cfg} {n : Nat} {log : List (List Bool)},
      Trace (M.step A) M.queryAt c e n log →
      ∀ {i : Nat}, i + n = k → replay M input ((List.ofFn ans).take i) = c →
      replay M input ((List.ofFn ans).take k) = e := by
    intro c e n log htr
    induction htr with
    | refl => intro i hi hcur; subst hi; exact hcur
    | @next u v _ r _ step _ ih =>
      intro i hi hcur
      have hj : i < T := by omega
      have hstep : advance M u (ans ⟨i, hj⟩) = v := by
        obtain ⟨l, reg, stk⟩ := u
        cases l with
        | none => cases step
        | some l =>
          cases ec : M.calls l with
          | false =>
            simp only [Machine.step, ec, Bool.false_eq_true, ↓reduceIte] at step
            simp only [advance, instruction, ec, Bool.false_eq_true, ↓reduceIte]
            exact Option.some.inj step
          | true =>
            have hc := hcert ⟨i, hj⟩ (by rw [hcur]; simp [Machine.queryAt, ec])
            rw [hcur] at hc
            have hb := sound _ _ _ hc
            simp only [Machine.step, ec, ↓reduceIte] at step
            simp only [advance, instruction, ec, ↓reduceIte, hb, query]
            exact Option.some.inj step
      exact ih (i := i + 1) (by omega) (by rw [take_ofFn_succ ans hj, Batch.replay_snoc, hcur, hstep])
  have h := haux tr (Nat.zero_add k) rfl
  rw [← List.take_append_drop k (List.ofFn ans), replay, List.foldl_append]
  change ((List.ofFn ans).drop k).foldl (advance M) (replay M input ((List.ofFn ans).take k)) = d
  rw [h]
  generalize (List.ofFn ans).drop k = bs
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.foldl_cons, advance, stop]; exact ih

private def checkTraceBuild (M : Machine) (A : List Bool → Bool) (input : List Bool) : Nat → List Bool
  | 0 => []
  | r + 1 => checkTraceBuild M A input r ++ [A (query M (replay M input (checkTraceBuild M A input r)))]

private theorem checkTrace_honest {pw : Nat} {M : Machine} {A : List Bool → Bool}
    {chk : List Bool → Bool → Transcript pw → Bool}
    {T k : Nat} {input : List Bool} {d : M.base.Cfg} {qs : List (List Bool)}
    (tr : Trace (M.step A) M.queryAt (initial M input) d k qs) (hk : k ≤ T) (stop : d.l = none)
    (cov : ∀ q ∈ qs, ∃ y, chk q (A q) y = true) :
    ∃ (ans : Transcript T) (proofs : Transcript (T * pw)),
      checkTrace M chk T input ans proofs = true ∧ replay M input (List.ofFn ans) = d := by
  have blen : ∀ r, (checkTraceBuild M A input r).length = r := fun r => by
    induction r with | zero => rfl | succ r ih => simp [checkTraceBuild, ih]
  have btake : ∀ {j r}, j ≤ r → (checkTraceBuild M A input r).take j = checkTraceBuild M A input j := by
    intro j r h; induction r with
    | zero => cases j with | zero => rfl | succ _ => omega
    | succ r ih =>
      by_cases e : j = r + 1
      · subst e; exact List.take_of_length_le (by rw [blen])
      · rw [checkTraceBuild, List.take_append_of_le_length (by rw [blen]; omega)]; exact ih (by omega)
  have bget : ∀ {r j} (hj : j < r),
      (checkTraceBuild M A input r)[j]'(by rw [blen]; exact hj) =
        A (query M (replay M input (checkTraceBuild M A input j))) := by
    intro r; induction r with
    | zero => intro j hj; omega
    | succ r ih =>
      intro j hj
      by_cases h : j < r
      · simp only [checkTraceBuild]; rw [List.getElem_append_left (by rw [blen]; exact h)]; exact ih h
      · have e : j = r := by omega
        subst e
        simp only [checkTraceBuild]
        rw [List.getElem_append_right (by rw [blen])]
        simp [blen]
  let ans : Transcript T := fun j => (checkTraceBuild M A input T)[j.val]'(by rw [blen]; exact j.isLt)
  have hof : List.ofFn ans = checkTraceBuild M A input T := by
    apply List.ext_getElem <;> simp [blen, ans]
  have hstep : ∀ {c e : M.base.Cfg} {n : Nat} {log : List (List Bool)},
      Trace (M.step A) M.queryAt c e n log →
      ∀ {i : Nat}, i + n = k → replay M input (checkTraceBuild M A input i) = c →
      replay M input (checkTraceBuild M A input k) = e ∧
      ∀ j, i ≤ j → j < k → (M.queryAt (replay M input (checkTraceBuild M A input j))).isSome = true →
        query M (replay M input (checkTraceBuild M A input j)) ∈ log := by
    intro c e n log htr; induction htr with
    | refl => intro i hi hc; subst hi; exact ⟨hc, fun _ _ _ => by omega⟩
    | @next u v _ r _ step _ ih =>
      intro i hi hc
      have hnxt : replay M input (checkTraceBuild M A input (i + 1)) = v := by
        rw [checkTraceBuild, Batch.replay_snoc, hc]
        obtain ⟨l, reg, stk⟩ := u
        cases l with
        | none => cases step
        | some l =>
          cases ec : M.calls l with
          | false =>
            simp only [Machine.step, ec, Bool.false_eq_true, ↓reduceIte] at step
            simp only [advance, instruction, ec, Bool.false_eq_true, ↓reduceIte]
            exact Option.some.inj step
          | true =>
            simp only [Machine.step, ec, ↓reduceIte] at step
            simp only [advance, instruction, ec, ↓reduceIte, query]
            exact Option.some.inj step
      obtain ⟨hend, hmem⟩ := ih (i := i + 1) (by omega) hnxt
      refine ⟨hend, fun j h1 h2 hq => ?_⟩
      simp only [List.mem_append]
      by_cases hij : j = i
      · subst hij; left; rw [hc] at hq ⊢
        obtain ⟨l, reg, stk⟩ := u
        cases l with
        | none => cases hq
        | some l =>
          simp only [Machine.queryAt, Option.bind_some] at hq ⊢
          split at hq
          · rename_i hcl; simp [hcl, query]
          · cases hq
      · exact Or.inr (hmem j (by omega) h2 hq)
  obtain ⟨hend, hmem⟩ := hstep tr (Nat.zero_add k) rfl
  have hfin : ∀ j, k ≤ j → replay M input (checkTraceBuild M A input j) = d := by
    intro j hj; induction j with
    | zero => cases k with | zero => exact hend | succ _ => omega
    | succ j ih =>
      by_cases h : k ≤ j
      · rw [checkTraceBuild, Batch.replay_snoc, ih h]; simp [advance, stop]
      · have e : j + 1 = k := by omega
        rwa [e]
  have hex : ∀ j : Fin T, ∃ y : Transcript pw,
      (M.queryAt (replay M input ((List.ofFn ans).take j.val))).isSome = true →
        chk (query M (replay M input ((List.ofFn ans).take j.val))) (ans j) y = true := by
    intro j; rw [hof, btake (Nat.le_of_lt j.isLt)]
    by_cases h : j.val < k
    · by_cases hq : (M.queryAt (replay M input (checkTraceBuild M A input j.val))).isSome = true
      · obtain ⟨y, hy⟩ := cov _ (hmem j.val (Nat.zero_le _) h hq)
        exact ⟨y, fun _ => by change chk _ ((checkTraceBuild M A input T)[j.val]'_) y = true; rwa [bget j.isLt]⟩
      · exact ⟨fun _ => false, fun e => (hq e).elim⟩
    · refine ⟨fun _ => false, fun hq => ?_⟩
      rw [hfin j.val (by omega)] at hq
      cases d with | mk l _ _ => simp only at stop; subst stop; cases hq
  choose f hf using hex
  obtain ⟨proofs, hp⟩ := table_onto_bits T pw f
  exact ⟨ans, proofs, checkTrace_iff.mpr fun j hj => by rw [hp]; exact hf j hj, by rw [hof]; exact hfin T hk⟩

set_option maxHeartbeats 2100000 in
/-- A single unary coverage test, fixed before the choice of a PH language,
checks the threshold on all padded parity inputs and all public tapes. -/
theorem parity_sampling_window (h : InBPPNPBatch parityLanguage) :
    ∃ (tags : Polynomial Nat) (full : Nat → Nat → Prop) (base : Nat → Nat) (D : ParityFilter.Probe),
      (∀ m, D.high m (base m)) ∧
      (∀ m t, ¬ full m t → D.low m t) ∧
      InPiTwo (ParityFilter.language full) ∧
      (∀ m, base m < tags.eval m ∧ full m (base m)) ∧
      (∀ m, Antitone (full m)) ∧ ∀ L, InPH L →
        (∀ chosen : Nat → Nat → Prop,
          (∀ m t, chosen m t → full m t) →
          (∀ m, ∃ t : Fin (tags.eval m), base m ≤ t.val ∧ chosen m t.val) →
          ParityFilter.Uses tags chosen L) ∧ InSigmaTwoLogAdvice L ∧ InThetaThree L := by
  obtain ⟨Badv, c₀, p₀, V₀, center, margin, hmarg, weaker, good⟩ := parity_am_calibrated h
  let D := ParityFilter.referenceProbe V₀ c₀ p₀ margin hmarg
  let adv (n : Nat) : Fin (Badv.eval n) :=
    ⟨(center n).val - margin n, lt_of_le_of_lt (Nat.sub_le _ _) (center n).isLt⟩
  have probe := ParityFilter.reference_bounds V₀ c₀ p₀ margin hmarg Badv center good
  let rawTest (z : List Bool) (tag : Nat) (b : Bool)
      (r : Transcript (c₀.eval z.length)) (y : Transcript (p₀.eval z.length)) : Bool :=
    decide (V₀.generate (frame z (frame (ThresholdEncoding.unary tag)
      (b :: frame (List.ofFn r) (List.ofFn y)))) = [true])
  let rOne (N : Nat) := fgmCoins (c₀.eval N)
  let pOne (N : Nat) := fgmProof (c₀.eval N) (p₀.eval N)
  let reps (N : Nat) := N + 2
  let rBig (N : Nat) := reps N * rOne N
  let pBig (N : Nat) := reps N * pOne N
  let repTest (z : List Bool) (tag : Nat) (b : Bool)
      (R : Transcript (rBig z.length)) (y : Transcript (pBig z.length)) : Bool :=
    (List.ofFn fun i : Fin (reps z.length) =>
      fgmTest (c₀.eval z.length) (p₀.eval z.length) (rawTest z tag b)
        (readTable R i) (readTable y i)).all id
  let checkPad (m tag : Nat) (R : Transcript (rBig (m + 15))) (w : List Bool) (b : Bool)
      (y : Transcript (pBig (m + 15))) : Bool :=
    decide (w.length ≤ m) &&
      repTest (padParity m w) tag b
        (congrArg (fun k => Transcript (rBig k)) (padParity_length m w).symm ▸ R)
        (congrArg (fun k => Transcript (pBig k)) (padParity_length m w).symm ▸ y)
  have checkPad_writer : ∀ {X : Type} {s : X → List Bool} {m tag : X → Nat} {w : X → List Bool} {b : X → Bool}
      (hm : Counts s m) (htag : Counts s tag)
      (R : ∀ x, Transcript (rBig (m x + 15))) (hR : Writes s (fun x => List.ofFn (R x)))
      (hw : Writes s w) (hb : Tests s b)
      (y : ∀ x, Transcript (pBig (m x + 15))) (hy : Writes s (fun x => List.ofFn (y x))),
      Tests s (fun x => checkPad (m x) (tag x) (R x) (w x) (b x) (y x)) := by
    intro X s m tag w b hm htag R hR hw hb y hy
    let N (x : X) := m x + 15
    have hN : Counts s N := hm.add (Counts.constant _ 15)
    have hK : Counts s (fun x => reps (N x)) := hN.add (Counts.constant _ 2)
    obtain ⟨hr1, hp1⟩ := fgm_counts (hN.eval c₀) (hN.eval p₀)
    have hpad := padParity_writer hm hw
    have hfit := hw.length.le hm
    let RR (x : X) := reps (N x)
    have col := Counts.column s RR
    have hRi := Writes.subrow (m := fun z : Rows RR => RR z.1) (hr1.row RR) (hR.row RR) (fun z => z.2) col
    have hyi := Writes.subrow (m := fun z : Rows RR => RR z.1) (hp1.row RR) (hy.row RR) (fun z => z.2) col
    have hN1 := hN.row RR
    have htag1 := htag.row RR
    have hb1 := hb.row RR
    have hpad1 := hpad.row RR
    let f0 (z : Rows RR) (r0 : Transcript (c₀.eval (N z.1))) (y0 : Transcript (p₀.eval (N z.1))) : Bool :=
      decide (V₀.generate (frame (padParity (m z.1) (w z.1))
        (frame (ThresholdEncoding.unary (tag z.1))
          (b z.1 :: frame (List.ofFn r0) (List.ofFn y0)))) = [true])
    have hf0 : ∀ {Y : Type} {t : Y → List Bool} (u : Y → Rows RR)
        (r0 : ∀ y, Transcript (c₀.eval (N (u y).1))) (y0 : ∀ y, Transcript (p₀.eval (N (u y).1))),
        Writes t (fun y => rowInput s RR (u y)) → Writes t (fun y => List.ofFn (r0 y)) →
        Writes t (fun y => List.ofFn (y0 y)) → Tests t (fun y => f0 (u y) (r0 y) (y0 y)) := by
      intro Y t u r0 y0 hu hr0 hy0
      have hw1 := (hpad1.pull u hu).pair ((htag1.pull u hu).unary.pair ((hb1.pull u hu).append (hr0.pair hy0)))
      exact (hw1.map (g := V₀.generate) ⟨V₀, rfl⟩).equalWord (Writes.fixed _ [true])
    have hfgm := fgmTest_writer (hN1.eval c₀) (hN1.eval p₀) f0 hf0
      (fun z => readTable (R z.1) z.2) hRi (fun z => readTable (y z.1) z.2) hyi
    have hall : Tests s (fun x => (List.ofFn fun i : Fin (reps (N x)) =>
        fgmTest (c₀.eval (N x)) (p₀.eval (N x)) (f0 ⟨x, i⟩) (readTable (R x) i) (readTable (y x) i)).all id) :=
      Tests.allBits hK (fun x i => fgmTest (c₀.eval (N x)) (p₀.eval (N x)) (f0 ⟨x, i⟩)
        (readTable (R x) i) (readTable (y x) i)) hfgm
    refine (hfit.and hall).same fun x => ?_
    unfold checkPad repTest rawTest
    congr 1
    have hgen : ∀ (z : List Bool) (he : z.length = m x + 15)
        (Rz : Transcript (rBig (m x + 15))) (yz : Transcript (pBig (m x + 15))),
        (List.ofFn fun i : Fin (reps (m x + 15)) =>
          fgmTest (c₀.eval (m x + 15)) (p₀.eval (m x + 15))
            (fun r0 y0 => decide (V₀.generate (frame z (frame (ThresholdEncoding.unary (tag x))
              (b x :: frame (List.ofFn r0) (List.ofFn y0)))) = [true]))
            (readTable Rz i) (readTable yz i)).all id =
        (List.ofFn fun i : Fin (reps z.length) =>
          fgmTest (c₀.eval z.length) (p₀.eval z.length)
            (fun r0 y0 => decide (V₀.generate (frame z (frame (ThresholdEncoding.unary (tag x))
              (b x :: frame (List.ofFn r0) (List.ofFn y0)))) = [true]))
            (readTable (congrArg (fun k => Transcript (rBig k)) he.symm ▸ Rz) i)
            (readTable (congrArg (fun k => Transcript (pBig k)) he.symm ▸ yz) i)).all id := by
      intro z he Rz yz
      generalize hzlen : z.length = zl at he
      cases he; rfl
    exact hgen (padParity (m x) (w x)) (padParity_length (m x) (w x)) (R x) (y x)
  let challenge (m : Nat) := m + 1 + rBig (m + 15)
  let reply (m : Nat) := 1 + pBig (m + 15)
  let coverage (m tag : Nat) (x : Transcript (challenge m)) (y : Transcript (reply m)) :=
    let left := readPair (m := m + 1) (n := rBig (m + 15)) x
    let right := readPair (m := 1) (n := pBig (m + 15)) y
    checkPad m tag left.2 (PaddedBatch.Decode.address m left.1).val (right.1 0) right.2
  let full (m tag : Nat) := ∀ x, ∃ y, coverage m tag x y = true
  have hfull : InPiTwo (ParityFilter.language full) := by
    refine ParityFilter.coverage_pi_two (p := challenge) (q := reply) ?_ coverage ?_
    · intro X s m hm
      have hn := hm.add (Counts.constant _ 15)
      obtain ⟨hr, hp⟩ := fgm_counts (hn.eval c₀) (hn.eval p₀)
      have hk := hn.add (Counts.constant _ 2)
      exact ⟨(hm.add (Counts.constant _ 1)).add (hk.mul hr),
        (Counts.constant _ 1).add (hk.mul hp)⟩
    · intro X s m t hm ht x y hx hy
      obtain ⟨hw, hr⟩ := Writes.blocks (n := fun a => rBig (m a + 15))
        (hm.add (Counts.constant _ 1)) hx
      obtain ⟨hb, hp⟩ := Writes.blocks (n := fun a => pBig (m a + 15))
        (Counts.constant _ 1) hy
      exact checkPad_writer hm ht _ hr (UniformCheck.address_writer hm _ hw)
        (Tests.digit hb (fun _ => 0) (Counts.constant _ 0)) _ hp
  have hchar (z : List Bool) : characteristic parityLanguage z = wordCircuitParity z :=
    Bool.eq_iff_iff.mpr (@decide_eq_true_iff (parityLanguage z) (Classical.propDecidable _))
  have hperf (N : Nat) (z : List Bool) (hz : z.length = N) (b : Bool) :
      let tag := (adv N).val
      (b = characteristic parityLanguage z →
          ∀ r : Transcript (rOne z.length), ∃ y : Transcript (pOne z.length),
            fgmTest (c₀.eval z.length) (p₀.eval z.length) (rawTest z (center N).val b) r y = true) ∧
        (b ≠ characteristic parityLanguage z →
          4 * eventCount (Transcript (rOne z.length))
            (fun r => ∃ y : Transcript (pOne z.length),
              fgmTest (c₀.eval z.length) (p₀.eval z.length) (rawTest z tag b) r y = true) ≤
            Fintype.card (Transcript (rOne z.length))) := by
      intro tag
      refine ⟨fun heq => (fgmTest_correct (rawTest z (center N).val b) true ?_).1 rfl,
              fun hne => (fgmTest_correct (rawTest z tag b) false ?_).2 rfl⟩
      · refine (Nat.mul_le_mul_left 3 (eventCount_mono fun r hr hok => ?_)).trans (good z)
        obtain ⟨y, hy⟩ := (hok (center N).val b).1 (by rw [hz]) heq
        apply hr
        exact @decide_eq_true _ (Classical.propDecidable _) ⟨y, by simp [rawTest, hy]⟩
      · refine (Nat.mul_le_mul_left 3 (eventCount_mono fun r hr hok => ?_)).trans (good z)
        apply hr
        exact @decide_eq_false _ (Classical.propDecidable _) fun ⟨y, hy⟩ =>
          hne ((hok tag b).2.1 (by rw [hz]) ⟨y, by simpa [rawTest] using hy⟩)
  have hcomp_pad (m : Nat) (y : List Bool) (hy : y.length ≤ m) (R : Transcript (rBig (m + 15))) :
      let N := m + 15
      let tag := (center N).val
      ∃ prf : Transcript (pBig N), checkPad m tag R y (characteristic parityLanguage y) prf = true := by
      intro N tag
      let z := padParity m y
      have hzl : z.length = N := padParity_length m y
      have hzp : characteristic parityLanguage z = characteristic parityLanguage y := by
        rw [hchar, hchar, padParity_parity hy]
      let R' : Transcript (rBig z.length) := congrArg (fun k => Transcript (rBig k)) hzl.symm ▸ R
      have hex_i (i : Fin (reps z.length)) : ∃ yi, fgmTest (c₀.eval z.length) (p₀.eval z.length)
          (rawTest z tag (characteristic parityLanguage y)) (readTable R' i) yi = true :=
        (hperf N z hzl (characteristic parityLanguage y)).1 hzp.symm (readTable R' i)
      choose f hf using hex_i
      obtain ⟨prf', hprf'⟩ := table_onto_bits (reps z.length) (pOne z.length) f
      have hrr : ∀ {a b : Nat} (e : a = b) (p0 : Transcript (pBig a)),
          congrArg (fun k => Transcript (pBig k)) e.symm ▸ congrArg (fun k => Transcript (pBig k)) e ▸ p0 = p0 := by
        rintro a _ rfl p0; rfl
      refine ⟨congrArg (fun k => Transcript (pBig k)) hzl ▸ prf', ?_⟩
      simp only [checkPad, hy, decide_true, Bool.true_and]
      change repTest z tag (characteristic parityLanguage y) R'
        (congrArg (fun k => Transcript (pBig k)) hzl.symm ▸ congrArg (fun k => Transcript (pBig k)) hzl ▸ prf') = true
      rw [hrr hzl prf']
      dsimp only [repTest]
      rw [List.all_eq_true]
      intro bb hbb; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hbb
      dsimp only [id_eq]; rw [hprf']; exact hf i
  have keep (m : Nat) : full m (center (m + 15)).val := by
    intro x
    let left := readPair (m := m + 1) (n := rBig (m + 15)) x
    let w := PaddedBatch.Decode.address m left.1
    obtain ⟨z, hz⟩ := hcomp_pad m w.val w.property left.2
    obtain ⟨y, hy⟩ := pair_onto_bits 1 _ (fun _ => characteristic parityLanguage w.val, z)
    refine ⟨y, ?_⟩
    simp only [coverage, hy]
    exact hz
  have mono {i j : Nat} (le : i ≤ j) (m : Nat) (r : Transcript (rBig (m + 15)))
      (y : List Bool) (b : Bool) (z : Transcript (pBig (m + 15)))
      (ok : checkPad m j r y b z = true) : checkPad m i r y b z = true := by
    simp only [checkPad, Bool.and_eq_true] at ok ⊢
    refine ⟨ok.1, List.all_eq_true.mpr ?_⟩
    intro v hv
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hv
    have src := List.all_eq_true.mp ok.2 _ (List.mem_ofFn.mpr ⟨l, rfl⟩)
    have sub (u : Transcript (c₀.eval (padParity m y).length))
        (v : Transcript (p₀.eval (padParity m y).length)) :
        rawTest (padParity m y) j b u v = true → rawTest (padParity m y) i b u v = true := by
      simp only [rawTest, decide_eq_true_eq]
      exact weaker _ b u v i j le
    exact fgm_mono sub _ _ src
  have down (m : Nat) {i j : Nat} (le : i ≤ j) (fj : full m j) : full m i := by
    intro x
    obtain ⟨y, hy⟩ := fj x
    exact ⟨y, mono le m _ _ _ _ hy⟩
  have keepLow (m : Nat) : full m (adv (m + 15)).val := down m (Nat.sub_le _ _) (keep m)
  refine ⟨Badv.comp (X + 15), full, fun m => (adv (m + 15)).val, D,
    fun m => (probe m).1,
    fun m t nf => (probe m).2 t (lt_of_not_ge fun le => nf (down m le (keep m))), hfull,
    fun m => ⟨by simpa only [eval_comp, eval_add, eval_X, eval_ofNat] using (adv (m + 15)).isLt,
      keepLow m⟩, fun m _ _ le => down m le, ?_⟩
  intro L hl
  obtain ⟨B, clock, both⟩ := ShiftBatch.of_ph hl
  obtain ⟨cap, hcap⟩ := ShiftBatch.permitted_bound clock
  obtain ⟨Msr, tsr, rank, hMsr⟩ := parity_self_reducible
  obtain ⟨pF, hpF⟩ := unary_bound clock.1
  obtain ⟨pS, hpS⟩ := unary_bound clock.2.1
  obtain ⟨pK, hpK⟩ := unary_bound clock.2.2.1
  let mAt (n : Nat) := cap.eval n
  let NAt (n : Nat) := mAt n + 15
  -- Size polynomials in `n = w.length`
  let idn := (Writes.input (id : List Bool → List Bool)).length
  have hN0 := (idn.eval cap).add (Counts.constant _ 15)
  obtain ⟨hr1_0, hp1_0⟩ := fgm_counts (hN0.eval c₀) (hN0.eval p₀)
  have hRB0 : Counts (id : List Bool → List Bool) (fun w => rBig (NAt w.length)) :=
    (hN0.add (Counts.constant _ 2)).mul hr1_0
  have hPB0 : Counts (id : List Bool → List Bool) (fun w => pBig (NAt w.length)) :=
    (hN0.add (Counts.constant _ 2)).mul hp1_0
  obtain ⟨pRB, hpRB⟩ := unary_bound (f := fun n => rBig (NAt n)) hRB0
  obtain ⟨pPB, hpPB⟩ := unary_bound (f := fun n => pBig (NAt n)) hPB0
  let confLen (n : Nat) := (mAt n + 1) + (pBig (NAt n) + pBig (NAt n))
  let srLen (n : Nat) := (mAt n + 1) + (1 + (pBig (NAt n) + (tsr.eval (mAt n) + tsr.eval (mAt n) * pBig (NAt n))))
  let mainLen (n : Nat) := B.second n + (B.count n + B.count n * pBig (NAt n))
  let accFirst (n : Nat) := B.first n + rBig (NAt n)
  let accSecond (n : Nat) := confLen n + (srLen n + mainLen n)
  let ntFirst (n : Nat) := (mAt n + 1) + rBig (NAt n)
  let ntSecond (n : Nat) := 1 + pBig (NAt n)
  let exPoly : Polynomial Nat := pF + pRB + cap + 1
  let faPoly : Polynomial Nat := (cap + 1 + 2 * pPB) + (cap + 1 + 1 + pPB + tsr.comp cap + tsr.comp cap * pPB) +
    (pS + pK + pK * pPB) + (1 + pPB)
  have hex_acc (n : Nat) : accFirst n ≤ exPoly.eval n := by
    have := hpF n; have := hpRB n; simp [accFirst, exPoly]; omega
  have hex_nt (n : Nat) : ntFirst n ≤ exPoly.eval n := by
    have := hpRB n; simp [ntFirst, mAt, exPoly]; omega
  have hfa_acc (n : Nat) : accSecond n ≤ faPoly.eval n := by
    have h1 := hpPB n; have h2 := hpS n; have h3 := hpK n
    have h4 := Nat.mul_le_mul_left (tsr.eval (cap.eval n)) h1
    have h5 := Nat.mul_le_mul h3 h1
    simp only [accSecond, confLen, srLen, mainLen, mAt, faPoly, eval_add, eval_mul, eval_ofNat, eval_one, eval_comp]
    omega
  have hfa_nt (n : Nat) : ntSecond n ≤ faPoly.eval n := by
    have := hpPB n
    simp only [ntSecond, faPoly, eval_add, eval_mul, eval_ofNat, eval_one, eval_comp]
    omega
  let unpackW (u : List Bool) : List Bool := (u.drop ((indexOnes.apply false u).length + 1)).take (indexOnes.apply false u).length
  let unpackTag (u : List Bool) : Nat := (indexOnes.apply false ((u.drop ((indexOnes.apply false u).length + 1)).drop (indexOnes.apply false u).length)).length
  have hunpackW_le (u : List Bool) : (unpackW u).length ≤ u.length := by
    simp [unpackW]
  have hunpack_frame (w : List Bool) (tag : Nat) :
      unpackW (frame w (ThresholdEncoding.unary tag)) = w ∧
      unpackTag (frame w (ThresholdEncoding.unary tag)) = tag := by
    have hi : (indexOnes.apply false (frame w (ThresholdEncoding.unary tag))).length = w.length := by
      rw [frame, List.append_assoc, first_ones, List.length_replicate]
    have hd : (frame w (ThresholdEncoding.unary tag)).drop (w.length + 1) = w ++ ThresholdEncoding.unary tag := by
      rw [frame, List.append_assoc, ← ThresholdEncoding.unary_length, List.drop_append_length]
    refine ⟨by simp [unpackW, hi, hd], ?_⟩
    have htail : (w ++ ThresholdEncoding.unary tag).drop w.length = ThresholdEncoding.unary tag := List.drop_left' rfl
    dsimp only [unpackTag]
    rw [hi, hd, htail]
    have h1 := first_ones tag []
    simp only [List.append_nil] at h1
    rw [h1, List.length_replicate]
  let accCore (w : List Bool) (tag : Nat) (x : Transcript (accFirst w.length))
      (y : Transcript (accSecond w.length)) : Bool :=
    let n := w.length
    let m := mAt n
    let N := NAt n
    let left := readPair (m := B.first n) (n := rBig N) x
    let r1 := readPair (m := confLen n) (n := srLen n + mainLen n) y
    let r2 := readPair (m := srLen n) (n := mainLen n) r1.2
    let c1 := readPair (m := m + 1) (n := pBig N + pBig N) r1.1
    let c2 := readPair (m := pBig N) (n := pBig N) c1.2
    let cy := (PaddedBatch.Decode.address m c1.1).val
    let okConf := !(checkPad m tag left.2 cy true c2.1 && checkPad m tag left.2 cy false c2.2)
    let s1 := readPair (m := m + 1) (n := 1 + (pBig N + (tsr.eval m + tsr.eval m * pBig N))) r2.1
    let s2 := readPair (m := 1) (n := pBig N + (tsr.eval m + tsr.eval m * pBig N)) s1.2
    let s3 := readPair (m := pBig N) (n := tsr.eval m + tsr.eval m * pBig N) s2.2
    let s4 := readPair (m := tsr.eval m) (n := tsr.eval m * pBig N) s3.2
    let sy := (PaddedBatch.Decode.address m s1.1).val
    let sb := s2.1 0
    let okSR := !(checkPad m tag left.2 sy sb s3.1 &&
      checkTrace Msr (checkPad m tag left.2) (tsr.eval m) sy s4.1 s4.2) ||
      (report Msr (replay Msr sy (List.ofFn s4.1)) == sb)
    let m1 := readPair (m := B.second n) (n := B.count n + B.count n * pBig N) r2.2
    let m2 := readPair (m := B.count n) (n := B.count n * pBig N) m1.2
    let okCert := (List.ofFn fun i : Fin (B.count n) =>
      checkPad m tag left.2 (B.ask w left.1 m1.1 i) (m2.1 i) (readTable m2.2 i)).all id
    let okMain := !okCert || B.read n true m2.1
    okConf && okSR && okMain
  let ntCore (w : List Bool) (tag : Nat) (x : Transcript (ntFirst w.length))
      (y : Transcript (ntSecond w.length)) : Bool :=
    let n := w.length
    let m := mAt n
    let N := NAt n
    let left := readPair (m := m + 1) (n := rBig N) x
    let right := readPair (m := 1) (n := pBig N) y
    !(checkPad m tag left.2 (PaddedBatch.Decode.address m left.1).val (right.1 0) right.2)
  have acc_writer : ∀ {X : Type} {s : X → List Bool} (w : X → List Bool) (tag : X → Nat)
      (x : ∀ a, Transcript (accFirst (w a).length)) (y : ∀ a, Transcript (accSecond (w a).length)),
      Writes s w → Counts s tag → Writes s (fun a => List.ofFn (x a)) → Writes s (fun a => List.ofFn (y a)) →
      Tests s (fun a => accCore (w a) (tag a) (x a) (y a)) := by
    intro X s w tag x y hw htag hx hy
    have hm := hw.length.eval cap
    have hN := hm.add (Counts.constant _ 15)
    obtain ⟨hr1, hp1⟩ := fgm_counts (hN.eval c₀) (hN.eval p₀)
    have hRB : Counts s (fun a => rBig (NAt (w a).length)) := (hN.add (Counts.constant _ 2)).mul hr1
    have hPB : Counts s (fun a => pBig (NAt (w a).length)) := (hN.add (Counts.constant _ 2)).mul hp1
    have htsr := hm.eval tsr
    have hbf := clock.1.pull w hw
    have hbs := clock.2.1.pull w hw
    have hbk := clock.2.2.1.pull w hw
    have hcl : Counts s (fun a => confLen (w a).length) := (hm.add (Counts.constant _ 1)).add (hPB.add hPB)
    have hsl : Counts s (fun a => srLen (w a).length) :=
      (hm.add (Counts.constant _ 1)).add ((Counts.constant _ 1).add (hPB.add (htsr.add (htsr.mul hPB))))
    obtain ⟨hbx, hR⟩ := Writes.blocks (n := fun a => rBig (NAt (w a).length)) hbf hx
    obtain ⟨hr_1, hrr_1⟩ := Writes.blocks (n := fun a => srLen (w a).length + mainLen (w a).length) hcl hy
    obtain ⟨hr_2, hrr_2⟩ := Writes.blocks (n := fun a => mainLen (w a).length) hsl hrr_1
    obtain ⟨hc1, hcr1⟩ := Writes.blocks (n := fun a => pBig (NAt (w a).length) + pBig (NAt (w a).length))
      (hm.add (Counts.constant _ 1)) hr_1
    obtain ⟨hc2, hcr2⟩ := Writes.blocks (n := fun a => pBig (NAt (w a).length)) hPB hcr1
    have hcy := UniformCheck.address_writer hm _ hc1
    have hokConf := ((checkPad_writer hm htag _ hR hcy (Tests.fixed _ true) _ hc2).and
      (checkPad_writer hm htag _ hR hcy (Tests.fixed _ false) _ hcr2)).not
    obtain ⟨hs1, hsr1⟩ := Writes.blocks (n := fun a => 1 + (pBig (NAt (w a).length) + (tsr.eval (mAt (w a).length) + tsr.eval (mAt (w a).length) * pBig (NAt (w a).length))))
      (hm.add (Counts.constant _ 1)) hr_2
    obtain ⟨hs2, hsr2⟩ := Writes.blocks (n := fun a => pBig (NAt (w a).length) + (tsr.eval (mAt (w a).length) + tsr.eval (mAt (w a).length) * pBig (NAt (w a).length)))
      (Counts.constant _ 1) hsr1
    obtain ⟨hs3, hsr3⟩ := Writes.blocks (n := fun a => tsr.eval (mAt (w a).length) + tsr.eval (mAt (w a).length) * pBig (NAt (w a).length)) hPB hsr2
    obtain ⟨hs4, hsr4⟩ := Writes.blocks (n := fun a => tsr.eval (mAt (w a).length) * pBig (NAt (w a).length)) htsr hsr3
    have hsy := UniformCheck.address_writer hm _ hs1
    have hsb := Tests.digit hs2 (fun _ => 0) (Counts.constant _ 0)
    have hsr_chk := checkPad_writer hm htag _ hR hsy hsb _ hs3
    have hsr_tr : Tests s (fun a => checkTrace Msr (checkPad (mAt (w a).length) (tag a) (readPair (x a)).2)
        (tsr.eval (mAt (w a).length)) (PaddedBatch.Decode.address (mAt (w a).length) (readPair (readPair (readPair (y a)).2).1).1).val
        (readPair (readPair (readPair (readPair (readPair (readPair (y a)).2).1).2).2).2).1
        (readPair (readPair (readPair (readPair (readPair (readPair (y a)).2).1).2).2).2).2) := by
      let TT (a : X) := tsr.eval (mAt (w a).length)
      have col := Counts.column s TT
      have pref := (hs4.row TT).take col
      have flag := Batch.history_flag Msr (hsy.row TT) pref
      have qw := (Batch.result_writer Msr (hsy.row TT) pref false).eq fun _ => rfl
      have bit := Tests.digit (hs4.row TT) (fun z => z.2) col
      have prf := Writes.subrow (m := fun z : Rows TT => TT z.1) (hPB.row TT) (hsr4.row TT) (fun z => z.2) col
      have chk := checkPad_writer (hm.row TT) (htag.row TT) _ (hR.row TT) qw bit _ prf
      exact Tests.allBits htsr _ (flag.not.or chk)
    have hsr_rep : Tests s (fun a =>
        report Msr (replay Msr
          (PaddedBatch.Decode.address (mAt (w a).length)
            (readPair (readPair (readPair (y a)).2).1).1).val
          (List.ofFn (readPair (readPair (readPair (readPair (readPair (readPair (y a)).2).1).2).2).2).1))) :=
      (Batch.result_writer Msr hsy hs4 true).eq fun _ => rfl
    have hsr_eq : Tests s (fun a =>
        report Msr (replay Msr
          (PaddedBatch.Decode.address (mAt (w a).length)
            (readPair (readPair (readPair (y a)).2).1).1).val
          (List.ofFn (readPair (readPair (readPair (readPair (readPair (readPair (y a)).2).1).2).2).2).1)) ==
        (readPair (readPair (readPair (readPair (y a)).2).1).2).1 0) :=
      (hsr_rep.xor hsb).not.eq fun _ =>
        congrArg (· :: []) ((by decide : ∀ a b : Bool, (!(a ^^ b)) = (a == b)) _ _)
    have hokSR := (hsr_chk.and hsr_tr).not.or hsr_eq
    obtain ⟨hm1, hmr1⟩ := Writes.blocks (n := fun a => B.count (w a).length + B.count (w a).length * pBig (NAt (w a).length)) hbs hrr_2
    obtain ⟨hm2, hmr2⟩ := Writes.blocks (n := fun a => B.count (w a).length * pBig (NAt (w a).length)) hbk hmr1
    let KK (a : X) := B.count (w a).length
    have colK := Counts.column s KK
    have hqK := clock.2.2.2.1.pull
      (fun z : Rows KK => (⟨⟨w z.1, (readPair (x z.1)).1, (readPair (readPair (readPair (y z.1)).2).2).1⟩, z.2⟩ : Rows B.num))
      (colK.unary.append ((hw.pair (hbx.pair hm1)).row KK))
    have hbitK := Tests.digit (hm2.row KK) (fun z => z.2) colK
    have hprfK := Writes.subrow (m := fun z : Rows KK => KK z.1) (hPB.row KK) (hmr2.row KK) (fun z => z.2) colK
    have hokCert := Tests.allBits hbk
      (fun a i => checkPad (mAt (w a).length) (tag a) (readPair (x a)).2
        (B.ask (w a) (readPair (x a)).1 (readPair (readPair (readPair (y a)).2).2).1 i)
        ((readPair (readPair (readPair (readPair (y a)).2).2).2).1 i)
        (readTable (readPair (readPair (readPair (readPair (y a)).2).2).2).2 i))
      (checkPad_writer (hm.row KK) (htag.row KK) _ (hR.row KK) hqK hbitK _ hprfK)
    have hreadK := clock.2.2.2.2.pull
      (fun a : X => (⟨w a, true, (readPair (readPair (readPair (readPair (y a)).2).2).2).1⟩ : B.Output))
      (hw.pair ((Writes.fixed _ [true]).append hm2))
    exact (hokConf.and hokSR).and (hokCert.not.or hreadK)
  have nt_writer : ∀ {X : Type} {s : X → List Bool} (w : X → List Bool) (tag : X → Nat)
      (x : ∀ a, Transcript (ntFirst (w a).length)) (y : ∀ a, Transcript (ntSecond (w a).length)),
      Writes s w → Counts s tag → Writes s (fun a => List.ofFn (x a)) → Writes s (fun a => List.ofFn (y a)) →
      Tests s (fun a => ntCore (w a) (tag a) (x a) (y a)) := by
    intro X s w tag x y hw htag hx hy
    have hm := hw.length.eval cap
    have hN := hm.add (Counts.constant _ 15)
    obtain ⟨hr1, _⟩ := fgm_counts (hN.eval c₀) (hN.eval p₀)
    have hRB : Counts s (fun a => rBig (NAt (w a).length)) := (hN.add (Counts.constant _ 2)).mul hr1
    obtain ⟨hyc, hR⟩ := Writes.blocks (n := fun a => rBig (NAt (w a).length)) (hm.add (Counts.constant _ 1)) hx
    obtain ⟨hb1, hz1⟩ := Writes.blocks (n := fun a => pBig (NAt (w a).length)) (Counts.constant _ 1) hy
    exact (checkPad_writer hm htag _ hR (UniformCheck.address_writer hm _ hyc)
      (Tests.digit hb1 (fun _ => 0) (Counts.constant _ 0)) _ hz1).not
  have hacc_cnt : ∀ {X : Type} {s : X → List Bool} {w : X → List Bool}, Writes s w →
      Counts s (fun a => accFirst (w a).length) ∧ Counts s (fun a => accSecond (w a).length) := by
    intro X s w hw
    have hm := hw.length.eval cap
    have hN := hm.add (Counts.constant _ 15)
    obtain ⟨hr1, hp1⟩ := fgm_counts (hN.eval c₀) (hN.eval p₀)
    have hRB := (hN.add (Counts.constant _ 2)).mul hr1
    have hPB := (hN.add (Counts.constant _ 2)).mul hp1
    have htsr := hm.eval tsr
    exact ⟨(clock.1.pull w hw).add hRB,
      ((hm.add (Counts.constant _ 1)).add (hPB.add hPB)).add
        (((hm.add (Counts.constant _ 1)).add ((Counts.constant _ 1).add (hPB.add (htsr.add (htsr.mul hPB))))).add
          ((clock.2.1.pull w hw).add ((clock.2.2.1.pull w hw).add ((clock.2.2.1.pull w hw).mul hPB))))⟩
  have hnt_cnt : ∀ {X : Type} {s : X → List Bool} {w : X → List Bool}, Writes s w →
      Counts s (fun a => ntFirst (w a).length) ∧ Counts s (fun a => ntSecond (w a).length) := by
    intro X s w hw
    have hm := hw.length.eval cap
    have hN := hm.add (Counts.constant _ 15)
    obtain ⟨hr1, hp1⟩ := fgm_counts (hN.eval c₀) (hN.eval p₀)
    exact ⟨(hm.add (Counts.constant _ 1)).add ((hN.add (Counts.constant _ 2)).mul hr1),
      (Counts.constant _ 1).add ((hN.add (Counts.constant _ 2)).mul hp1)⟩
  let AccLang (u : List Bool) : Prop :=
    ∃ x : Transcript (accFirst (unpackW u).length), ∀ y : Transcript (accSecond (unpackW u).length),
      accCore (unpackW u) (unpackTag u) x y = true
  let NTLang (u : List Bool) : Prop :=
    ∃ x : Transcript (ntFirst (unpackW u).length), ∀ y : Transcript (ntSecond (unpackW u).length),
      ntCore (unpackW u) (unpackTag u) x y = true
  have hunpack_w : ∀ {X : Type} {s u : X → List Bool}, Writes s u →
      Writes s (fun a => unpackW (u a)) ∧ Counts s (fun a => unpackTag (u a)) := by
    intro X s u hu
    have hl := hu.ones
    have hr := hu.drop (hl.add (Counts.constant _ 1))
    exact ⟨hr.take hl, (hr.drop hl).ones⟩
  have hAcc_s2 : InSigmaTwo AccLang := by
    let exF (n : Nat) := exPoly.eval n
    let faF (n : Nat) := faPoly.eval n
    have hEx : Counts (id : List Bool → List Bool) (fun w => exF w.length) := idn.eval exPoly
    have hFa : Counts (id : List Bool → List Bool) (fun w => faF w.length) := idn.eval faPoly
    refine UniformTwo.padded hEx hFa
      (fun u (x : Transcript (exF u.length)) (y : Transcript (faF u.length)) =>
        let w := unpackW u
        accCore w (unpackTag u)
          (padCoinPrefix ((hex_acc w.length).trans (nat_polynomial_eval_monotone exPoly (hunpackW_le u))) x)
          (padCoinPrefix ((hfa_acc w.length).trans (nat_polynomial_eval_monotone faPoly (hunpackW_le u))) y))
      ?_ ?_
    · intro X s u x y hu hx hy
      obtain ⟨hw, htag⟩ := hunpack_w hu
      obtain ⟨h1, h2⟩ := hacc_cnt hw
      exact acc_writer _ _ _ _ hw htag
        (prefix_writer h1 (fun a => (hex_acc _).trans (nat_polynomial_eval_monotone exPoly (hunpackW_le (u a)))) _ hx)
        (prefix_writer h2 (fun a => (hfa_acc _).trans (nat_polynomial_eval_monotone faPoly (hunpackW_le (u a)))) _ hy)
    · intro u
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨x', rfl⟩ := prefix_onto ((hex_acc (unpackW u).length).trans (nat_polynomial_eval_monotone exPoly (hunpackW_le u))) x
        exact ⟨x', fun y' => hx _⟩
      · rintro ⟨x', hx'⟩
        refine ⟨padCoinPrefix ((hex_acc (unpackW u).length).trans (nat_polynomial_eval_monotone exPoly (hunpackW_le u))) x', fun y => ?_⟩
        obtain ⟨y', rfl⟩ := prefix_onto ((hfa_acc (unpackW u).length).trans (nat_polynomial_eval_monotone faPoly (hunpackW_le u))) y
        exact hx' y'
  -- Semantics of `AccLang` and `NTLang`
  have hAcc_iff (w : List Bool) (tag : Nat) :
      AccLang (frame w (ThresholdEncoding.unary tag)) ↔
        ∃ x : Transcript (accFirst w.length), ∀ y : Transcript (accSecond w.length), accCore w tag x y = true := by
    obtain ⟨huw, hut⟩ := hunpack_frame w tag
    change (∃ x, ∀ y, accCore (unpackW (frame w (ThresholdEncoding.unary tag)))
      (unpackTag (frame w (ThresholdEncoding.unary tag))) x y = true) ↔ _
    rw [hut]
    generalize unpackW (frame w (ThresholdEncoding.unary tag)) = v at huw ⊢
    subst huw; rfl
  have hNT_iff (w : List Bool) (tag : Nat) :
      NTLang (frame w (ThresholdEncoding.unary tag)) ↔
        ∃ x : Transcript (ntFirst w.length), ∀ y : Transcript (ntSecond w.length), ntCore w tag x y = true := by
    obtain ⟨huw, hut⟩ := hunpack_frame w tag
    change (∃ x, ∀ y, ntCore (unpackW (frame w (ThresholdEncoding.unary tag)))
      (unpackTag (frame w (ThresholdEncoding.unary tag))) x y = true) ↔ _
    rw [hut]
    generalize unpackW (frame w (ThresholdEncoding.unary tag)) = v at huw ⊢
    subst huw; rfl
  have hacc_sound (w : List Bool) (tag : Nat)
      (hnt : ¬ NTLang (frame w (ThresholdEncoding.unary tag)))
      (ha : AccLang (frame w (ThresholdEncoding.unary tag))) : L w := by
    obtain ⟨x, hx⟩ := (hAcc_iff w tag).mp ha
    let n := w.length; let m := mAt n; let N := NAt n
    let bx := (readPair (m := B.first n) (n := rBig N) x).1
    let R := (readPair (m := B.first n) (n := rBig N) x).2
    have hparts (v1 : Transcript (confLen n)) (v2 : Transcript (srLen n)) (v3 : Transcript (mainLen n)) :
        let s1 := readPair (m := m + 1) (n := 1 + (pBig N + (tsr.eval m + tsr.eval m * pBig N))) v2
        let s2 := readPair (m := 1) (n := pBig N + (tsr.eval m + tsr.eval m * pBig N)) s1.2
        let s3 := readPair (m := pBig N) (n := tsr.eval m + tsr.eval m * pBig N) s2.2
        let s4 := readPair (m := tsr.eval m) (n := tsr.eval m * pBig N) s3.2
        let sy := (PaddedBatch.Decode.address m s1.1).val
        let sb := s2.1 0
        let m1 := readPair (m := B.second n) (n := B.count n + B.count n * pBig N) v3
        let m2 := readPair (m := B.count n) (n := B.count n * pBig N) m1.2
        let okCert := (List.ofFn fun i : Fin (B.count n) =>
          checkPad m tag R (B.ask w bx m1.1 i) (m2.1 i) (readTable m2.2 i)).all id
        (!(checkPad m tag R sy sb s3.1 &&
          checkTrace Msr (checkPad m tag R) (tsr.eval m) sy s4.1 s4.2) ||
          (report Msr (replay Msr sy (List.ofFn s4.1)) == sb)) = true ∧
        (!okCert || B.read n true m2.1) = true := by
      obtain ⟨r2, hr2⟩ := pair_onto_bits (srLen n) (mainLen n) (v2, v3)
      obtain ⟨v, hv⟩ := pair_onto_bits (confLen n) (srLen n + mainLen n) (v1, r2)
      have h := hx v
      dsimp only [accCore] at h
      rw [hv, hr2, Bool.and_eq_true, Bool.and_eq_true] at h
      exact ⟨h.1.2, h.2⟩
    have htot_R (y : List Bool) (hy : y.length ≤ m) :
        ∃ (b : Bool) (z : Transcript (pBig N)), checkPad m tag R y b z = true := by
      by_contra hnone
      apply hnt
      rw [hNT_iff w tag]
      obtain ⟨yc, hyc⟩ := PaddedBatch.Decode.address_onto m ⟨y, hy⟩
      obtain ⟨nx, hnx⟩ := pair_onto_bits (m + 1) (rBig N) (yc, R)
      refine ⟨nx, fun ny => ?_⟩
      dsimp only [ntCore]
      rw [hnx, hyc]
      let rny := readPair (m := 1) (n := pBig N) ny
      cases ec : checkPad m tag R y (rny.1 0) rny.2
      · dsimp only [rny] at ec; simp
      · exact (hnone ⟨_, _, ec⟩).elim
    have hsr_sound : ∀ (r : Nat) (y : List Bool), rank y = r → y.length ≤ m →
        ∀ (by_ : Bool) (py : Transcript (pBig N)), checkPad m tag R y by_ py = true →
          by_ = characteristic parityLanguage y := by
      intro r
      induction r using Nat.strong_induction_on with
      | h r ih =>
        intro y hr hylen by_ py hpy
        obtain ⟨qs, ⟨d, ⟨k, hk, tr⟩, stop, out⟩, hdec⟩ := hMsr y
        have hk' : k ≤ tsr.eval m := hk.trans (nat_polynomial_eval_monotone tsr hylen)
        have hcov : ∀ z ∈ qs, ∃ ev, checkPad m tag R z (characteristic parityLanguage z) ev = true := by
          intro z hz
          obtain ⟨hzlen, hzrk⟩ := hdec z hz
          obtain ⟨bz, ez, hez⟩ := htot_R z (hzlen.trans hylen)
          exact ⟨ez, ih (rank z) (hr ▸ hzrk) z rfl (hzlen.trans hylen) bz ez hez ▸ hez⟩
        obtain ⟨ans, prf, hcert, hrep⟩ := checkTrace_honest tr hk' stop hcov
        obtain ⟨yc, hyc⟩ := PaddedBatch.Decode.address_onto m ⟨y, hylen⟩
        obtain ⟨s4, hs4⟩ := pair_onto_bits (tsr.eval m) (tsr.eval m * pBig N) (ans, prf)
        obtain ⟨s3, hs3⟩ := pair_onto_bits (pBig N) _ (py, s4)
        obtain ⟨s2, hs2⟩ := pair_onto_bits 1 _ (fun _ => by_, s3)
        obtain ⟨v2, hv2⟩ := pair_onto_bits (m + 1) _ (yc, s2)
        have hs := (hparts (fun _ => false) v2 (fun _ => false)).1
        rw [hv2, hs2, hs3, hs4, hyc] at hs
        change (!(checkPad m tag R y by_ py && checkTrace Msr (checkPad m tag R) (tsr.eval m) y ans prf) ||
          (report Msr (replay Msr y (List.ofFn ans)) == by_)) = true at hs
        rw [hpy, hcert, hrep, report, out] at hs
        exact (beq_iff_eq.mp (by simpa using hs)).symm
    have hLw : L w ↔ true = characteristic L w := by
      simp [characteristic, eq_comm (a := true), @decide_eq_true_iff _ (Classical.propDecidable _)]
    rw [hLw, both w true]
    refine ⟨bx, fun by_ => ?_⟩
    have hcov_i (i : Fin (B.count n)) : ∃ ev, checkPad m tag R (B.ask w bx by_ i)
        (characteristic parityLanguage (B.ask w bx by_ i)) ev = true := by
      have hfit := hcap w bx by_ i
      obtain ⟨bi, ei, hei⟩ := htot_R (B.ask w bx by_ i) hfit
      exact ⟨ei, hsr_sound (rank _) _ rfl hfit bi ei hei ▸ hei⟩
    choose evs hevs using hcov_i
    obtain ⟨prf, hprf⟩ := table_onto_bits (B.count n) (pBig N) evs
    obtain ⟨m2, hm2⟩ := pair_onto_bits (B.count n) (B.count n * pBig N)
      (fun i => characteristic parityLanguage (B.ask w bx by_ i), prf)
    obtain ⟨v3, hv3⟩ := pair_onto_bits (B.second n) _ (by_, m2)
    have hm_ok := (hparts (fun _ => false) (fun _ => false) v3).2
    rw [hv3, hm2] at hm_ok
    have hall_c : (List.ofFn fun i : Fin (B.count n) =>
        checkPad m tag R (B.ask w bx by_ i) (characteristic parityLanguage (B.ask w bx by_ i))
          (readTable prf i)).all id = true := by
      rw [List.all_eq_true]; intro bb hbb; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hbb
      dsimp only [id_eq]; rw [hprf]; exact hevs i
    change (!((List.ofFn fun i : Fin (B.count n) =>
        checkPad m tag R (B.ask w bx by_ i) (characteristic parityLanguage (B.ask w bx by_ i))
          (readTable prf i)).all id) || B.read n true _) = true at hm_ok
    rw [hall_c, Bool.not_true, Bool.false_or] at hm_ok
    exact hm_ok
  have upper (w : List Bool) (t : Nat) (ht : (adv (NAt w.length)).val ≤ t) :
      L w → AccLang (frame w (ThresholdEncoding.unary t)) := by
    classical
    let n := w.length
    let m := mAt n
    let N := NAt n
    let tag := (adv N).val
    rw [hAcc_iff w t]
    · intro hLw
      let castR {a b : Nat} (e : a = b) (r : Transcript (rOne a)) : Transcript (rOne b) := e ▸ r
      let bad (x : Transcript N) (r : Transcript (rOne N)) : Prop :=
        let z := List.ofFn x
        ∃ y, fgmTest (c₀.eval z.length) (p₀.eval z.length)
          (rawTest z tag (!characteristic parityLanguage z))
          (castR (List.length_ofFn.symm) r) y = true
      have hbad (x : Transcript N) : 2 * eventCount (Transcript (rOne N)) (bad x) ≤
          Fintype.card (Transcript (rOne N)) := by
        let z := List.ofFn x
        have h4 := (hperf N z List.length_ofFn (!characteristic parityLanguage z)).2
          (Bool.not_ne_self _)
        have h2 := (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)).trans h4
        have haux : ∀ (a : Nat) (u : List Bool) (hu : a = u.length),
            2 * eventCount (Transcript (rOne u.length)) (fun r => ∃ y,
              fgmTest (c₀.eval u.length) (p₀.eval u.length)
                (rawTest u tag (!characteristic parityLanguage u)) r y = true) ≤
              Fintype.card (Transcript (rOne u.length)) →
            2 * eventCount (Transcript (rOne a)) (fun r => ∃ y,
              fgmTest (c₀.eval u.length) (p₀.eval u.length)
                (rawTest u tag (!characteristic parityLanguage u)) (castR hu r) y = true) ≤
              Fintype.card (Transcript (rOne a)) := by
          intro a u hu; cases hu; exact id
        exact haux N z List.length_ofFn.symm h2
      have hsz : Fintype.card (Transcript N) < 2 ^ reps N := by
        simp only [Transcript, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, reps]
        exact Nat.pow_lt_pow_right (by decide) (by omega)
      obtain ⟨ts, hts⟩ := fixed_tapes_avoid (reps N) hsz bad hbad
      obtain ⟨R, hR⟩ := table_onto_bits (reps N) (rOne N) ts
      have hR_sound (y : List Bool) (b : Bool) (prf : Transcript (pBig N))
          (hc' : checkPad m t R y b prf = true) : b = characteristic parityLanguage y := by
        have hc := mono ht m R y b prf hc'
        simp only [checkPad, Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨hyl, hrep⟩ := hc
        let z := padParity m y
        have hzl : z.length = N := padParity_length m y
        have hzp : characteristic parityLanguage z = characteristic parityLanguage y := by
          rw [hchar, hchar, padParity_parity hyl]
        by_contra hne
        have hbn : b = !characteristic parityLanguage z := by
          rw [hzp]; revert hne; cases b <;> cases characteristic parityLanguage y <;> decide
        let xN : Transcript N := fun j => z.get (j.cast hzl.symm)
        obtain ⟨i, hi⟩ := hts xN
        have hxz : List.ofFn xN = z :=
          List.ext_getElem (by rw [List.length_ofFn, hzl]) (fun j hj _ => by rw [List.getElem_ofFn]; rfl)
        have hmi := (List.all_eq_true.mp hrep) _ (List.mem_ofFn.mpr ⟨i.cast (congrArg reps hzl.symm), rfl⟩)
        dsimp only [id_eq] at hmi
        apply hi
        have hauxR : ∀ {a b : Nat} (e : b = a) (h' : a = b) (R0 : Transcript (rBig a)) (j : Fin (reps a)),
            readTable (m := reps b) (n := rOne b)
              (congrArg (fun k => Transcript (rBig k)) e.symm ▸ R0) (j.cast (congrArg reps e.symm)) =
              castR h' (readTable (m := reps a) (n := rOne a) R0 j) := by
          rintro a _ rfl _ R0 j; rfl
        have haux : ∀ (u : List Bool) (hu : N = u.length) (b' : Bool),
            u = z → b' = b →
            fgmTest (c₀.eval z.length) (p₀.eval z.length) (rawTest z tag b)
              (readTable (congrArg (fun k => Transcript (rBig k)) hzl.symm ▸ R) (i.cast (congrArg reps hzl.symm)))
              (readTable (congrArg (fun k => Transcript (pBig k)) hzl.symm ▸ prf) (i.cast (congrArg reps hzl.symm))) = true →
            ∃ pr, fgmTest (c₀.eval u.length) (p₀.eval u.length) (rawTest u tag b') (castR hu (ts i)) pr = true := by
          rintro u hu b' rfl rfl hfg
          rw [hauxR hzl hu R i, hR] at hfg
          exact ⟨_, hfg⟩
        exact haux (List.ofFn xN) List.length_ofFn.symm (!characteristic parityLanguage (List.ofFn xN))
          hxz (by rw [hxz, hbn]) hmi
      have hLw' : true = characteristic L w := by
        simp [characteristic, hLw]
      obtain ⟨bx, hbx⟩ := (both w true).mp hLw'
      obtain ⟨ax, hax⟩ := pair_onto_bits (B.first n) (rBig N) (bx, R)
      refine ⟨ax, fun v => ?_⟩
      simp only [accCore, hax, Bool.and_eq_true]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.eq_false_iff, Bool.eq_false_iff, ← not_and_or]
        rintro ⟨e1, e2⟩
        exact absurd ((hR_sound _ _ _ e1).trans (hR_sound _ _ _ e2).symm) (by decide)
      · rw [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.eq_false_iff,
          Bool.eq_false_iff, ← not_and_or, ← imp_iff_not_or]
        rintro ⟨hc1, hc2⟩
        set y := (PaddedBatch.Decode.address m (readPair (readPair (readPair v).2).1).1).val
        have hyl : y.length ≤ m := (PaddedBatch.Decode.address m _).property
        obtain ⟨qs, ⟨d, ⟨k, hk, tr⟩, stop, out⟩, _⟩ := hMsr y
        have hrep := checkTrace_agrees tr (hk.trans (nat_polynomial_eval_monotone tsr hyl)) stop
          hR_sound hc2
        rw [hrep, report, out, hR_sound _ _ _ hc1]; simp
      · rw [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ← imp_iff_not_or]
        intro hc
        have hans : (readPair (readPair (readPair (readPair v).2).2).2).1 =
            fun i => characteristic parityLanguage (B.ask w bx (readPair (readPair (readPair v).2).2).1 i) :=
          funext fun i => hR_sound _ _ _ ((List.all_eq_true.mp hc) _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
        rw [hans]; exact hbx _
  have hcoverage (w : List Bool) (t : Nat) :
      full (mAt w.length) t ↔ ¬ NTLang (frame w (ThresholdEncoding.unary t)) := by
    rw [hNT_iff, not_exists]
    unfold full
    apply forall_congr'
    intro x
    rw [not_forall]
    apply exists_congr
    intro y
    change coverage _ _ x y = true ↔ ¬ (!coverage (mAt w.length) t x y) = true
    simp
  have hgood_adv (w : List Bool) :=
    And.intro ((hcoverage w _).mp (keepLow (mAt w.length))) (upper w _ le_rfl)
  refine ⟨?_, ?_, ?_⟩
  · intro chosen sound existsTag
    refine ⟨cap, AccLang, hAcc_s2, fun w => ?_⟩
    constructor
    · intro hLw
      obtain ⟨t, ht, yes⟩ := existsTag (mAt w.length)
      exact ⟨t, yes, upper w _ ht hLw⟩
    · rintro ⟨t, ht, ha⟩
      exact hacc_sound w t.val ((hcoverage w t.val).mp (sound _ _ ht)) ha
  · refine ⟨Badv.comp (cap + 15), AccLang, fun n =>
        ⟨(adv (NAt n)).val, by simp [NAt, mAt]⟩, hAcc_s2, fun w => ?_⟩
    exact ⟨(hgood_adv w).2, hacc_sound w _ (hgood_adv w).1⟩
  · -- Combine `NTLang` (tag `false`) and `AccLang` (tag `true`) into one `Σ₂^p` oracle.
    let Ora (z : List Bool) : Prop := if z.headD false then AccLang z.tail else NTLang z.tail
    have hOra_s2 : InSigmaTwo Ora := by
      let exF (n : Nat) := exPoly.eval n
      let faF (n : Nat) := faPoly.eval n
      have hEx : Counts (id : List Bool → List Bool) (fun w => exF w.length) := idn.eval exPoly
      have hFa : Counts (id : List Bool → List Bool) (fun w => faF w.length) := idn.eval faPoly
      refine UniformTwo.padded hEx hFa
        (fun z (x : Transcript (exF z.length)) (y : Transcript (faF z.length)) =>
          let u := z.tail
          let w := unpackW u
          have hwz : w.length ≤ z.length := (hunpackW_le u).trans (by simp [u])
          if z.headD false then
            accCore w (unpackTag u)
              (padCoinPrefix ((hex_acc w.length).trans (nat_polynomial_eval_monotone exPoly hwz)) x)
              (padCoinPrefix ((hfa_acc w.length).trans (nat_polynomial_eval_monotone faPoly hwz)) y)
          else
            ntCore w (unpackTag u)
              (padCoinPrefix ((hex_nt w.length).trans (nat_polynomial_eval_monotone exPoly hwz)) x)
              (padCoinPrefix ((hfa_nt w.length).trans (nat_polynomial_eval_monotone faPoly hwz)) y))
        ?_ ?_
      · intro X s z x y hz hx hy
        have hu : Writes s (fun a => (z a).tail) := (hz.drop (Counts.constant _ 1)).eq fun a => by simp
        obtain ⟨hw, htag⟩ := hunpack_w hu
        obtain ⟨ha1, ha2⟩ := hacc_cnt hw
        obtain ⟨hn1, hn2⟩ := hnt_cnt hw
        have hwz (a : X) : (unpackW (z a).tail).length ≤ (z a).length := (hunpackW_le _).trans (by simp)
        have hba := acc_writer _ _ _ _ hw htag
          (prefix_writer ha1 (fun a => (hex_acc _).trans (nat_polynomial_eval_monotone exPoly (hwz a))) _ hx)
          (prefix_writer ha2 (fun a => (hfa_acc _).trans (nat_polynomial_eval_monotone faPoly (hwz a))) _ hy)
        have hbn := nt_writer _ _ _ _ hw htag
          (prefix_writer hn1 (fun a => (hex_nt _).trans (nat_polynomial_eval_monotone exPoly (hwz a))) _ hx)
          (prefix_writer hn2 (fun a => (hfa_nt _).trans (nat_polynomial_eval_monotone faPoly (hwz a))) _ hy)
        have hhd : ∀ (c p q : Bool), (if c = true then [p] else [q]) = [if c = true then p else q] := by decide
        exact (Writes.branch hz.head hba hbn).eq fun a => hhd ((z a).headD false) _ _
      · intro z
        have hwz : (unpackW z.tail).length ≤ z.length := (hunpackW_le _).trans (by simp)
        cases eb : z.headD false <;> simp only [Ora, eb, Bool.false_eq_true, ↓reduceIte]
        · constructor
          · rintro ⟨x, hx⟩
            obtain ⟨x', rfl⟩ := prefix_onto ((hex_nt _).trans (nat_polynomial_eval_monotone exPoly hwz)) x
            exact ⟨x', fun y' => hx _⟩
          · rintro ⟨x', hx'⟩
            refine ⟨padCoinPrefix ((hex_nt _).trans (nat_polynomial_eval_monotone exPoly hwz)) x', fun y => ?_⟩
            obtain ⟨y', rfl⟩ := prefix_onto ((hfa_nt _).trans (nat_polynomial_eval_monotone faPoly hwz)) y
            exact hx' y'
        · constructor
          · rintro ⟨x, hx⟩
            obtain ⟨x', rfl⟩ := prefix_onto ((hex_acc _).trans (nat_polynomial_eval_monotone exPoly hwz)) x
            exact ⟨x', fun y' => hx _⟩
          · rintro ⟨x', hx'⟩
            refine ⟨padCoinPrefix ((hex_acc _).trans (nat_polynomial_eval_monotone exPoly hwz)) x', fun y => ?_⟩
            obtain ⟨y', rfl⟩ := prefix_onto ((hfa_acc _).trans (nat_polynomial_eval_monotone faPoly hwz)) y
            exact hx' y'
    let Bpoly : Polynomial Nat := Badv.comp (cap + 15)
    let slotPoly : Polynomial Nat := 2 * Bpoly
    let qOf (w : List Bool) (i : Fin (slotPoly.eval w.length)) : List Bool :=
      let t := i.val / 2
      let flag := i.val % 2 == 1
      flag :: frame w (ThresholdEncoding.unary t)
    let Dom := Σ w : List Bool, Transcript ((0 : Polynomial Nat).eval w.length)
    let src (a : Dom) := beforeInput a.1 a.2
    obtain ⟨hw, _⟩ := read_frame (s := src) (w := Sigma.fst) (r := fun a => List.ofFn a.2) (Writes.input src)
    have hK := hw.length.eval slotPoly
    have hq_w : Writes (rowInput src (fun a => slotPoly.eval a.1.length)) (fun z => qOf z.1.1 z.2) := by
      have col := Counts.column src (fun a => slotPoly.eval a.1.length)
      have hflag := (col.mod (Counts.constant _ 2)).equal (Counts.constant _ 1)
      have ht := col.div (Counts.constant _ 2)
      exact (hflag.append ((hw.row _).pair ht.unary)).eq fun _ => rfl
    obtain ⟨G, hG⟩ := writes_frameWords hK (fun a => qOf a.1) hq_w
    let postDom := Σ a : Dom, Transcript (slotPoly.eval a.1.length)
    let psrc (z : postDom) := src z.1 ++ List.ofFn z.2
    have hpb : Writes psrc (fun z => src z.1) := by
      obtain ⟨hw0, _⟩ := read_frame (s := psrc) (w := fun z => z.1.1)
        (r := fun z => List.ofFn z.1.2 ++ List.ofFn z.2)
        ((Writes.input psrc).eq fun z => by simp [psrc, src, beforeInput, frame, List.append_assoc])
      exact hw0.pair ((Writes.fixed _ []).eq fun z => (List.eq_nil_of_length_eq_zero (by simp)).symm)
    have hpr : Writes psrc (fun z => List.ofFn z.2) :=
      ((Writes.input psrc).drop hpb.length).eq fun z => List.drop_left
    have hpw := hw.pull (fun z : postDom => z.1) hpb
    have hBP := hpw.length.eval Bpoly
    let checkT (z : postDom) (t : Fin (Bpoly.eval z.1.1.length)) : Bool :=
      !(z.2 ⟨2 * t.val, by have := t.isLt; simp only [slotPoly, eval_mul, eval_ofNat]; omega⟩) &&
      z.2 ⟨2 * t.val + 1, by have := t.isLt; simp only [slotPoly, eval_mul, eval_ofNat]; omega⟩
    let BT (z : postDom) := Bpoly.eval z.1.1.length
    have colB := Counts.column psrc BT
    have hchkT : Tests (rowInput psrc BT) (fun z => checkT z.1 z.2) :=
      (Tests.digit (hpr.row BT) (fun z => ⟨2 * z.2.val, by have := z.2.isLt; dsimp only [BT] at this; simp only [slotPoly, eval_mul, eval_ofNat]; omega⟩)
        ((Counts.constant _ 2).mul colB)).not.and
      (Tests.digit (hpr.row BT) (fun z => ⟨2 * z.2.val + 1, by have := z.2.isLt; dsimp only [BT] at this; simp only [slotPoly, eval_mul, eval_ofNat]; omega⟩)
        (((Counts.constant _ 2).mul colB).add (Counts.constant _ 1)))
    obtain ⟨H, hH⟩ := Tests.some hBP checkT hchkT
    obtain ⟨M, rawTime, hM⟩ := nonadaptive_machine G H
    let inLen : Polynomial Nat := 2 * X + 1
    let dec : PolynomialSATBatchDecision :=
      { machine := M
        coins := 0
        time := rawTime.comp inLen
        batch := fun w _ => List.ofFn (qOf w)
        output := fun A w _ => decide (∃ t : Fin (Bpoly.eval w.length),
          !(A (qOf w ⟨2 * t.val, by have := t.isLt; simp only [slotPoly, eval_mul, eval_ofNat]; omega⟩)) &&
          A (qOf w ⟨2 * t.val + 1, by have := t.isLt; simp only [slotPoly, eval_mul, eval_ofNat]; omega⟩))
        runs := fun A w t => by
          have hr := hM A (src ⟨w, t⟩) (List.ofFn (qOf w)) (hG ⟨w, t⟩)
          obtain ⟨c, tr, stop, out⟩ := hr
          have hlen : (src ⟨w, t⟩).length = inLen.eval w.length := by
            simp [src, inLen, beforeInput, frame, ThresholdEncoding.unary_length]; omega
          have hout := hH ⟨⟨w, t⟩, fun i => A (qOf w i)⟩
          rw [List.map_ofFn] at out
          refine ⟨c, by rwa [eval_comp, ← hlen], stop, out.trans hout⟩ }
    refine ⟨Ora, hOra_s2, dec, fun _ => by simp [dec], fun w t => ?_⟩
    apply Bool.eq_iff_iff.mpr
    simp only [dec, characteristic, @decide_eq_true_iff _ (Classical.propDecidable _),
      decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true',
      @decide_eq_false_iff_not _ (Classical.propDecidable _)]
    have hq0 (k : Fin (Bpoly.eval w.length)) :
        Ora (qOf w ⟨2 * k.val, by have := k.isLt; simp only [slotPoly, eval_mul, eval_ofNat]; omega⟩) ↔
          NTLang (frame w (ThresholdEncoding.unary k.val)) := by
      simp [Ora, qOf, Nat.mul_div_right _ (by decide : 0 < 2)]
    have hq1 (k : Fin (Bpoly.eval w.length)) :
        Ora (qOf w ⟨2 * k.val + 1, by have := k.isLt; simp [slotPoly]; omega⟩) ↔
          AccLang (frame w (ThresholdEncoding.unary k.val)) := by
      simp [Ora, qOf, show (2 * k.val + 1) / 2 = k.val by omega,
        show (2 * k.val + 1) % 2 = 1 by omega]
    simp_rw [hq0, hq1]
    constructor
    · rintro ⟨k, hnt, hacc⟩; exact hacc_sound w k.val hnt hacc
    · intro hLw
      exact ⟨⟨(adv (NAt w.length)).val, by simp [Bpoly, NAt, mAt]⟩,
        (hgood_adv w).1, (hgood_adv w).2 hLw⟩

theorem parity_threshold_window (h : InBPPNPBatch parityLanguage) :
    ∃ (tags : Polynomial Nat) (full : Nat → Nat → Prop) (base : Nat → Nat),
      InPiTwo (ParityFilter.language full) ∧
      (∀ m, base m < tags.eval m ∧ full m (base m)) ∧
      (∀ m, Antitone (full m)) ∧ ∀ L, InPH L →
        (∀ chosen : Nat → Nat → Prop,
          (∀ m t, chosen m t → full m t) →
          (∀ m, ∃ t : Fin (tags.eval m), base m ≤ t.val ∧ chosen m t.val) →
          ParityFilter.Uses tags chosen L) ∧ InSigmaTwoLogAdvice L ∧ InThetaThree L := by
  obtain ⟨tags, full, base, _, _, _, rest⟩ := parity_sampling_window h
  exact ⟨tags, full, base, rest⟩

theorem parity_filter_core (h : InBPPNPBatch parityLanguage) :
    ∃ (tags : Polynomial Nat) (full : Nat → Nat → Prop),
      InPiTwo (ParityFilter.language full) ∧ ∀ L, InPH L →
        ParityFilter.Uses tags full L ∧ InSigmaTwoLogAdvice L ∧ InThetaThree L := by
  obtain ⟨tags, full, base, hp, keep, _, core⟩ := parity_threshold_window h
  refine ⟨tags, full, hp, fun L hl => ?_⟩
  obtain ⟨use, rest⟩ := core L hl
  exact ⟨use full (fun _ _ ht => ht) (fun m => ⟨⟨_, (keep m).1⟩, le_rfl, (keep m).2⟩), rest⟩

/-- Unconditional consequence of single-batch parity: `PH ⊆ Σ₂^p / O(log n)`. -/
theorem ph_in_sigma_two_log_advice (h : InBPPNPBatch parityLanguage)
    {L : List Bool → Prop} (hl : InPH L) : InSigmaTwoLogAdvice L :=
  by
    obtain ⟨_, _, _, use⟩ := parity_filter_core h
    exact (use L hl).2.1

/-- Unconditional consequence of single-batch parity: `PH ⊆ Θ₃^p = P^{Σ₂^p}_∥`. -/
theorem ph_in_theta_three (h : InBPPNPBatch parityLanguage)
    {L : List Bool → Prop} (hl : InPH L) : InThetaThree L :=
  by
    obtain ⟨_, _, _, use⟩ := parity_filter_core h
    exact (use L hl).2.2

end PHThetaThree

end NPOracle.H2Lowness
