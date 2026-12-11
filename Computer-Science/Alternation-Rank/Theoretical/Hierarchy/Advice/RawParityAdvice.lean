import Theoretical.Hierarchy.Advice.RawParityAdviceModel
import Theoretical.Hierarchy.Advice.RawParityDecisionTape
import Theoretical.Hierarchy.Advice.FixedCheckerTapes

open scoped BigOperators

namespace NPOracle.BinaryResidue

open LocalArithmetization LocalArithmetization.CoordinateCircuit BinarySumCheckField OracleDecision

private theorem guard_query_words_eval (limit : Nat) (tree : OracleDecision (List Bool) Bool)
    (raw : List Bool → Bool) (bounded : BoundedWord limit → Bool)
    (htrace : ∀ w ∈ tree.trace raw, ∃ h : w.length ≤ limit, bounded ⟨w, h⟩ = raw w) :
    (guardQueryWords limit tree).eval bounded = tree.eval raw := by
  induction tree with
  | result b => rfl
  | ask w next ih =>
    obtain ⟨hw, hagree⟩ := htrace w (by simp [trace])
    simp only [guardQueryWords, dite_eq_left hw, eval, hagree]
    exact ih _ (fun p hp => htrace p (by simp [trace, hp]))

private theorem coin_bound_mono {n m : Nat} (h : n ≤ m) :
    wordParityCoinCountBound n ≤ wordParityCoinCountBound m := by
  unfold wordParityCoinCountBound
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ h)
  apply Nat.size_le_size
  unfold target
  gcongr

private theorem query_length_bound_mono {n m : Nat} (h : n ≤ m) :
    wordParityQueryLengthBound n ≤ wordParityQueryLengthBound m := by
  dsimp only [wordParityQueryLengthBound, rawQueryWordBound, queryWordBound, wordParityFieldCap, target]
  gcongr

private theorem packed_wrong_answer_half (word : List Bool) (candidate : List Bool → Bool)
    (herror : candidate word ≠ wordCircuitParity word) :
    2 * eventCount (Fin (wordParityCoinCount word) → Bool)
      (fun bits => (checkPackedWordParityDecision word bits).eval candidate = true) ≤
      Fintype.card (Fin (wordParityCoinCount word) → Bool) := by
  let Tape := Fin (wordParityCoinCount word) → Bool
  let accepts (bits : Tape) := (checkPackedWordParityDecision word bits).eval candidate = true
  have hs := check_packed_word_parity_sound word candidate herror
  have hs' : (eventCount Tape accepts : ℝ) / (Fintype.card Tape : ℝ) ≤ 1 / 4 := by
    rw [← uniformPrior_event]
    apply (le_of_eq ?_).trans hs
    apply Finset.sum_congr rfl
    intro bits _
    change uniformPrior Tape bits * (@ite ℝ (accepts bits) (Classical.propDecidable _) 1 0) =
      uniformPrior Tape bits * ((indicator (accepts bits) 1 : Nat) : ℝ)
    by_cases he : accepts bits <;> simp [indicator, he]
  have hc : 0 < (Fintype.card Tape : ℝ) := by exact_mod_cast Fintype.card_pos
  have hf := (div_le_iff₀ hc).mp hs'
  have hb : (2 : ℝ) * eventCount Tape accepts ≤ Fintype.card Tape := by linarith
  exact_mod_cast hb

private theorem padded_coins_half {k cap : Nat} (h : k ≤ cap) (P : (Fin k → Bool) → Prop)
    (half : 2 * eventCount (Fin k → Bool) P ≤ Fintype.card (Fin k → Bool)) :
    2 * eventCount (Fin cap → Bool) (fun bits => P (padCoinPrefix h bits)) ≤ Fintype.card (Fin cap → Bool) := by
  obtain ⟨pad, rfl⟩ := Nat.exists_eq_add_of_le h
  let e := Fin.appendEquiv (α := Bool) k pad
  let sub := e.subtypeEquiv (p := fun pair => P pair.1) (q := fun bits => P (padCoinPrefix h bits)) (by
    intro pair
    have he : padCoinPrefix h (e pair) = pair.1 := by
      funext i
      change Fin.append pair.1 pair.2 (Fin.castAdd pad i) = pair.1 i
      exact Fin.append_left _ _ _
    rw [he])
  let prod : {pair : (Fin k → Bool) × (Fin pad → Bool) // P pair.1} ≃
      {bits : Fin k → Bool // P bits} × (Fin pad → Bool) :=
    ⟨fun pair => (⟨pair.val.1, pair.property⟩, pair.val.2), fun pair => ⟨(pair.1.val, pair.2), pair.1.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [eventCount_card, Nat.card_congr (sub.symm.trans prod), Nat.card_prod, ← eventCount_card, ← mul_assoc]
  refine (Nat.mul_le_mul_right _ half).trans_eq ?_
  simp [Nat.card_eq_fintype_card, pow_add]

private theorem bounded_parity_eval {length : Nat} (target : ParityAdviceAddress length)
    (hlen : target.val.length ≤ length) (tape : ParityAdviceTape length)
    (raw : List Bool → Bool) (candidate : ParityAdviceAddress length → Bool)
    (hagrees : ∀ addr, candidate addr = raw addr.val) :
    (boundedParityDecision length target tape).eval candidate =
      (checkPackedWordParityDecision target.val (padCoinPrefix
        ((word_parity_coin_count_bound target.val).trans (coin_bound_mono hlen)) tape)).eval raw := by
  have hcoins := (word_parity_coin_count_bound target.val).trans (coin_bound_mono hlen)
  simp only [boundedParityDecision, dite_eq_left hcoins, ite_eq_left hlen]
  apply guard_query_words_eval
  intro query hquery
  have hb := (check_word_parity_decision_query_bounds target.val raw _).2 query hquery
  exact ⟨hb.trans (query_length_bound_mono hlen), hagrees _⟩

theorem bounded_parity_complete {length : Nat} (target : ParityAdviceAddress length)
    (hlen : target.val.length ≤ length) (tape : ParityAdviceTape length) :
    (boundedParityDecision length target tape).eval (fun addr => wordCircuitParity addr.val) = true := by
  rw [bounded_parity_eval target hlen tape wordCircuitParity _ (fun _ => rfl)]
  exact check_packed_word_parity_complete target.val wordCircuitParity (fun _ => rfl) _

theorem bounded_parity_wrong_answer_half (length : Nat) (target : ParityAdviceAddress length)
    (candidate : ParityAdviceAddress length → Bool) (herror : candidate target ≠ wordCircuitParity target.val) :
    2 * eventCount (ParityAdviceTape length) (fun tape => (boundedParityDecision length target tape).eval candidate = true) ≤
      Fintype.card (ParityAdviceTape length) := by
  by_cases hlen : target.val.length ≤ length
  · let raw := extendBoundedWordAnswer candidate
    have hraw (addr : ParityAdviceAddress length) : candidate addr = raw addr.val := by
      simp [raw, extendBoundedWordAnswer, addr.property]
    have hbad : raw target.val ≠ wordCircuitParity target.val := (hraw target).symm.trans_ne herror
    simp_rw [bounded_parity_eval target hlen _ raw candidate hraw]
    exact padded_coins_half _ _ (packed_wrong_answer_half _ _ hbad)
  · simp [boundedParityDecision, hlen, eval, eventCount]

/-- One tape family works simultaneously for every advice, target, and
claimed answer in the indicated finite sets. A completely correct advice
certifies every run on each input of length at most `length`. -/
theorem raw_parity_fixed_tapes {Advice Witness : Type} [Fintype Advice] (length k : Nat)
    (hsize : Fintype.card (Advice × ParityAdviceAddress length × Bool) < 2 ^ k)
    (verify : Advice → ParityAdviceAddress length → Bool → Witness → Bool) :
    ∃ tapes : Fin k → ParityAdviceTape length,
      (∀ a target guess, NoConflictingAnswers (verify a) → (∃ witness, verify a target guess witness = true) →
        (∀ j, CertifiedOutput (verify a) (boundedParityDecision length target (tapes j)) true) →
        guess = wordCircuitParity target.val) ∧
      (∀ a target, target.val.length ≤ length →
        (∀ addr, ∃ witness, verify a addr (wordCircuitParity addr.val) witness = true) →
        ∀ j, CertifiedOutput (verify a) (boundedParityDecision length target (tapes j)) true) := by
  obtain ⟨tapes, hsound⟩ := fixed_tapes_check_advice k hsize verify (fun addr => wordCircuitParity addr.val)
    (fun target _ tape => boundedParityDecision length target tape) (bounded_parity_wrong_answer_half length)
  refine ⟨tapes, hsound, ?_⟩
  intro a target hlen hgood j
  simpa only [bounded_parity_complete target hlen (tapes j)] using
    certify_actual_path (verify a) (fun addr => wordCircuitParity addr.val) (boundedParityDecision length target (tapes j))
      (fun addr _ => hgood addr)

theorem bounded_word_card (limit : Nat) : Fintype.card (BoundedWord limit) + 1 = 2 ^ (limit + 1) := by
  rw [← Fintype.card_congr (boundedWordEquiv limit), Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  induction limit with
  | zero => simp
  | succ limit ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [Nat.add_right_comm, ih, pow_succ]
    omega

/-- When the advice is encoded by at most `adviceBits` binary positions,
the common tape family has polynomial size in those positions and the
original input length. The list is chosen before any advice or input. -/
theorem raw_parity_fixed_tapes_bits {Advice Witness : Type} [Fintype Advice] (length adviceBits : Nat)
    (hadvice : Fintype.card Advice ≤ 2 ^ adviceBits)
    (verify : Advice → ParityAdviceAddress length → Bool → Witness → Bool) :
    ∃ tapes : Fin (rawParityFixedTapeCount length adviceBits) → ParityAdviceTape length,
      (∀ a target guess, NoConflictingAnswers (verify a) → (∃ witness, verify a target guess witness = true) →
        (∀ j, CertifiedOutput (verify a) (boundedParityDecision length target (tapes j)) true) →
        guess = wordCircuitParity target.val) ∧
      (∀ a target, target.val.length ≤ length →
        (∀ addr, ∃ witness, verify a addr (wordCircuitParity addr.val) witness = true) →
        ∀ j, CertifiedOutput (verify a) (boundedParityDecision length target (tapes j)) true) := by
  apply raw_parity_fixed_tapes length _ _ verify
  let cap := wordParityQueryLengthBound length
  have haddr : Fintype.card (ParityAdviceAddress length) < 2 ^ (cap + 1) := by
    have h := bounded_word_card cap
    change Fintype.card (BoundedWord cap) < _
    omega
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, rawParityFixedTapeCount,
    show adviceBits + wordParityQueryLengthBound length + 2 = adviceBits + (cap + 1) + 1 from by dsimp [cap]; omega,
    pow_succ, pow_add, mul_assoc]
  calc
    _ ≤ 2 ^ adviceBits * (Fintype.card (ParityAdviceAddress length) * 2) := Nat.mul_le_mul_right _ hadvice
    _ < _ := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right haddr (by decide)) (by positivity)

end NPOracle.BinaryResidue
