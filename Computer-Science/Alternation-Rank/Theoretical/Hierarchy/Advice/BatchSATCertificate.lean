import Theoretical.Hierarchy.Advice.BatchSATCertificateModel
import Theoretical.Hierarchy.Field.AffineBatchAdvice

open scoped BigOperators

namespace NPOracle.BatchAdvice

theorem circuit_sat_bit_true {w : Nat} (C : BooleanCircuit w) :
    circuitSATBit C = true ↔ ∃ assignment : Fin w → Bool, C.eval assignment = true := by
  classical
  simp [circuitSATBit]

private theorem count_bits_event {n : Nat} (b : Fin n → Bool) :
    countBits b = eventCount (Fin n) (fun i => b i = true) := by
  classical
  rw [countBits, List.sum_ofFn, eventCount, Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  cases b i <;> simp

private theorem mask_count_eq {t q : Nat} (mask : Fin t → Fin q → Bool) :
    countBits (fun i => mask (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) = yesCount mask := by
  rw [count_bits_event, yesCount, eventCount_card, eventCount_card]
  let e : {i : Fin (t * q) // mask (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 = true} ≃
      {p : Fin t × Fin q // mask p.1 p.2 = true} :=
    { toFun := fun i => ⟨finProdFinEquiv.symm i, i.property⟩
      invFun := fun p => ⟨finProdFinEquiv p, by simpa using p.property⟩
      left_inv := fun i => Subtype.ext (finProdFinEquiv.apply_symm_apply i.val)
      right_inv := fun p => Subtype.ext (finProdFinEquiv.symm_apply_apply p.val) }
  exact Nat.card_congr e

/-- The executable verifier accepts some assignment table exactly when the
specified mask has genuine YES answers, passes the threshold, and returns the claimed majority. -/
theorem check_sat_certificate_iff {w t q : Nat} (queries : Fin t → Fin q → BooleanCircuit w)
    (out : Fin t → (Fin q → Bool) → Bool) (threshold : Nat) (guess : Bool) (mask : Fin t → Fin q → Bool) :
    (∃ assignments, checkSATCertificates queries out threshold guess mask assignments = true) ↔
      truthful (fun i j => circuitSATBit (queries i j)) mask ∧ threshold ≤ yesCount mask ∧
        t < 2 * correctCount out mask guess := by
  classical
  have hcorrect : countBits (fun i => out i (mask i) == guess) = correctCount out mask guess := by
    simp [count_bits_event, correctCount]
  have hverify (assignments : Fin t → Fin q → Fin w → Bool) :
      checkSATCertificates queries out threshold guess mask assignments = true ↔
        (∀ i j, mask i j = true → (queries i j).eval (assignments i j) = true) ∧
          threshold ≤ yesCount mask ∧ t < 2 * correctCount out mask guess := by
    simp only [checkSATCertificates, Bool.and_eq_true, decide_eq_true_eq, mask_count_eq, hcorrect]
    have hslots : ((List.ofFn (fun slot : Fin (t * q) =>
        !mask (finProdFinEquiv.symm slot).1 (finProdFinEquiv.symm slot).2 ||
          (queries (finProdFinEquiv.symm slot).1 (finProdFinEquiv.symm slot).2).eval
            (assignments (finProdFinEquiv.symm slot).1 (finProdFinEquiv.symm slot).2))).all id = true) ↔
        ∀ i j, mask i j = true → (queries i j).eval (assignments i j) = true := by
      rw [List.all_eq_true]
      simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, id_eq,
        Bool.or_eq_true, Bool.not_eq_true']
      constructor
      · intro hs i j hi
        rcases hs (finProdFinEquiv (i, j)) with hb | hv
        · simp [hi] at hb
        · simpa using hv
      · intro hs slot
        by_cases hb : mask (finProdFinEquiv.symm slot).1 (finProdFinEquiv.symm slot).2 = true
        · exact Or.inr (hs _ _ hb)
        · exact Or.inl (Bool.eq_false_iff.mpr hb)
    rw [hslots]
    tauto
  constructor
  · rintro ⟨assignments, h⟩
    obtain ⟨hchecked, hcount, hmajority⟩ := (hverify assignments).mp h
    exact ⟨fun i j hm => (circuit_sat_bit_true _).mpr ⟨assignments i j, hchecked i j hm⟩, hcount, hmajority⟩
  · rintro ⟨htruth, hcount, hmajority⟩
    have hw : ∀ i j, ∃ x : Fin w → Bool, mask i j = true → (queries i j).eval x = true := by
      intro i j
      by_cases hm : mask i j = true
      · obtain ⟨x, hx⟩ := (circuit_sat_bit_true _).mp (htruth i j hm)
        exact ⟨x, fun _ => hx⟩
      · exact ⟨fun _ => false, fun he => (hm he).elim⟩
    choose assignments hchecked using hw
    exact ⟨assignments, (hverify assignments).mpr ⟨hchecked, hcount, hmajority⟩⟩

/-- The same tape advice and threshold give executable SAT-assignment
verifiers for both output values. -/
theorem fixed_batch_sat_certificate {Input Tape : Type} [Fintype Input] [Fintype Tape] [Nonempty Tape]
    {w : Nat} (inputBits q : Nat) (hq : 0 < q) (hin : Fintype.card Input ≤ 2 ^ inputBits)
    (label : Input → Bool) (queries : Input → Tape → Fin q → BooleanCircuit w)
    (out : Input → Tape → (Fin q → Bool) → Bool)
    (hmarginal : ∀ x y j,
      eventCount Tape (fun tape => circuitSATBit (queries x tape j) = true) =
        eventCount Tape (fun tape => circuitSATBit (queries y tape j) = true))
    (hcorrect : ∀ x, (99 / 100 : ℝ) ≤ FiniteConcentration.uniformMean
      (boundedScore label (fun u tape j => circuitSATBit (queries u tape j)) out x)) :
    let t := adviceTapeCount inputBits q
    ∃ (tapes : Fin t → Tape) (threshold : Nat), ∀ x guess,
      (∃ mask assignments, checkSATCertificates (fun i => queries x (tapes i))
        (fun i => out x (tapes i)) threshold guess mask assignments = true) ↔ guess = label x := by
  obtain ⟨tapes, threshold, h⟩ := fixed_advice_certifies_both inputBits q hq hin label
    (fun u tape j => circuitSATBit (queries u tape j)) out hmarginal hcorrect
  exact ⟨tapes, threshold, fun x guess => (exists_congr fun _ => check_sat_certificate_iff _ _ _ _ _).trans (h x guess)⟩

open LocalArithmetization in
/-- In the affine single-batch reduction, genuine assignments to the
ordinary SAT circuits replace the abstract YES-mask condition. -/
theorem affine_batch_sat_certificate {Input F Tape : Type}
    [Fintype Input] [Field F] [Fintype F] [Fintype Tape] [Nonempty Tape] {n w : Nat}
    (inputBits q : Nat) (hq : 0 < q) (hin : Fintype.card Input ≤ 2 ^ inputBits)
    (cs : List Constraint) (witnessSlots : Nat) (embed : Input → (Fin n → F))
    (nodes : Fin (degreeBound cs + 1) → F) (hnodes : Function.Injective nodes)
    (hnonzero : ∀ j, nodes j ≠ 0)
    (queries : Fin (degreeBound cs + 1) → (Fin n → F) → Tape → Fin q → BooleanCircuit w)
    (respond : Fin (degreeBound cs + 1) → (Fin n → F) → Tape → (Fin q → Bool) → F)
    (readBit : F → Bool) (errors : Nat)
    (herror : ∀ j u, eventCount Tape (fun tape =>
      respond j u tape (fun pos => circuitSATBit (queries j u tape pos)) ≠ inputValue cs witnessSlots u) ≤ errors)
    (hbudget : 100 * (degreeBound cs + 1) * errors ≤ Fintype.card Tape) :
    let t := adviceTapeCount inputBits ((degreeBound cs + 1) * q)
    ∃ (tapes : Fin t → ((Fin n → F) × Tape)) (threshold : Nat), ∀ x guess,
      (∃ mask assignments,
          checkSATCertificates (fun i => affineBatchQueries nodes queries (embed x) (tapes i))
            (fun i => affineBatchOut nodes respond readBit (embed x) (tapes i))
            threshold guess mask assignments = true) ↔ guess = readBit (inputValue cs witnessSlots (embed x)) := by
  obtain ⟨tapes, threshold, h⟩ := affine_batch_certifies_both inputBits q hq hin cs witnessSlots embed nodes
    hnodes hnonzero queries respond readBit circuitSATBit errors herror hbudget
  exact ⟨tapes, threshold, fun x guess => (exists_congr fun _ => check_sat_certificate_iff _ _ _ _ _).trans (h x guess)⟩

end NPOracle.BatchAdvice
