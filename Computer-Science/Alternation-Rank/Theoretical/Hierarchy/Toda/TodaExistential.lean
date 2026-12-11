import Theoretical.Hierarchy.Toda.TodaExistentialModel
import Theoretical.Machines.SAT.RawSATSingleParity
import Theoretical.Hierarchy.Advice.AdaptiveParityBits
import Theoretical.Machines.Circuits.UnboundedFormula

namespace NPOracle.TodaExistential

open ParityIsolation AdaptiveParityFlatten BinaryResidue UnboundedFormula

private def witnessEquiv (outer leaf : Nat) : Transcript (outer + leaf) ≃ Transcript outer × Transcript leaf where
  toFun := splitWitness
  invFun p := Fin.addCases p.1 p.2
  left_inv bits := by funext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [splitWitness]
  right_inv p := by apply Prod.ext <;> funext i <;> simp [splitWitness]

private theorem indicator_count {A : Type} [Fintype A] (P : A → Prop) :
    (∑ x : A, indicator (P x) (1 : Nat)) = eventCount A P := by
  classical
  unfold indicator eventCount
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

private theorem tensor_pair_count {outer leaf k : Nat} (verify : Transcript outer → Transcript leaf → Bool)
    (tape : Tape outer k) :
    eventCount (Transcript (outer + leaf)) (fun bits => tensorCheck verify tape (splitWitness bits).1 (splitWitness bits).2 = true) =
      ∑ x : Transcript outer, if hashValue tape (assignmentVector x) = 0 then
        eventCount (Transcript leaf) (fun w => verify x w = true) else 0 := by
  classical
  rw [← indicator_count, ← Equiv.sum_comp (witnessEquiv outer leaf).symm, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  have h (w : Transcript leaf) : splitWitness ((witnessEquiv outer leaf).symm (x, w)) = (x, w) :=
    (witnessEquiv outer leaf).apply_symm_apply (x, w)
  simp only [h]
  by_cases hz : hashValue tape (assignmentVector x) = 0
  · simp only [tensorCheck, hz, ite_true, indicator_count]
  · simp [tensorCheck, hz, indicator]

/-- Hashing a parity-defined predicate requires just one parity count of
the original verifier together with the outer zero-bucket check. -/
theorem tensor_parity {outer leaf k : Nat} (verify : Transcript outer → Transcript leaf → Bool) (tape : Tape outer k) :
    (eventCount (Transcript (outer + leaf)) (fun bits => tensorCheck verify tape (splitWitness bits).1 (splitWitness bits).2 = true) % 2 == 1) =
      (eventCount (Transcript outer) (fun x => parityBit verify x = true ∧ hashValue tape (assignmentVector x) = 0) % 2 == 1) := by
  classical
  rw [tensor_pair_count, ← indicator_count, Finset.sum_nat_mod]
  have per (x : Transcript outer) : ((if hashValue tape (assignmentVector x) = 0 then
      eventCount (Transcript leaf) (fun w => verify x w = true) else 0) % 2) =
      indicator (parityBit verify x = true ∧ hashValue tape (assignmentVector x) = 0) 1 := by
    by_cases hz : hashValue tape (assignmentVector x) = 0
    · simp only [hz, ite_true, and_true, parityBit, beq_iff_eq, indicator]
      have h : eventCount (Transcript leaf) (fun w => verify x w = true) % 2 < 2 := Nat.mod_lt _ (by decide)
      split <;> omega
    · simp [hz, indicator]
  simp only [per]

private theorem predicate_representation {n : Nat} (truth : Transcript n → Bool) :
    ∃ C : BooleanCircuit n, ∀ x, C.eval x = truth x := by
  let formula := UnboundedFormula.any (fun a : Fin (2 ^ n) =>
    .both (.literal (truth (binaryTranscript n a.val))) (.all fun i : Fin n =>
      if binaryTranscript n a.val i then .input i else .neg (.input i)))
  refine ⟨BooleanCircuit.ofFormula formula, fun x => ?_⟩
  rw [BooleanCircuit.eval_ofFormula]
  apply Bool.eq_iff_iff.mpr
  simp only [formula, eval_any, eval_both, Bool.and_eq_true, eval_literal, eval_all]
  have term (a : Fin (2 ^ n)) (i : Fin n) :
      (if binaryTranscript n a.val i then (UnboundedFormula.input i) else .neg (.input i)).eval x = true ↔
        binaryTranscript n a.val i = x i := by
    cases h : binaryTranscript n a.val i <;> cases hx : x i <;> simp [hx]
  simp only [term, ← funext_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro h
    exact ⟨⟨binaryValue x, binary_bound x⟩, by simpa [encode_binaryValue x], encode_binaryValue x⟩

private theorem restricted_parity {outer leaf k : Nat} (verify : Transcript outer → Transcript leaf → Bool)
    (circuit : BooleanCircuit outer) (hc : ∀ x, circuit.eval x = parityBit verify x) (tape : Tape outer k) :
    (eventCount (Transcript (outer + leaf)) (fun bits => tensorCheck verify tape (splitWitness bits).1 (splitWitness bits).2 = true) % 2 == 1) =
      wordCircuitParity (isolationQuery circuit tape) := by
  rw [tensor_parity, isolationQuery, wordCircuitParity, read_parity_circuit_encode]
  change _ = ((∑ x : Transcript outer, indicator ((restrictHash circuit tape).eval x = true) 1) % 2 == 1)
  rw [indicator_count]
  simp only [restrict_hash_eval, hc]

private theorem output_eq {outer leaf : Nat} (verify : Transcript outer → Transcript leaf → Bool)
    (circuit : BooleanCircuit outer) (hc : ∀ x, circuit.eval x = parityBit verify x) (tape : BatchTape outer) :
    existentialParity verify tape = batchOutput circuit wordCircuitParity tape := by
  rw [existentialParity, adaptive_parity_flatten_bits]
  have slot (j : Fin 9) (k : Fin (outer + 3)) :
      truthfulReplies (existentialProgram verify tape) (finProdFinEquiv (j, k)) =
        wordCircuitParity (isolationQuery circuit (tape j k)) := by
    have truthful := truthful_consistent (existentialProgram verify tape) (finProdFinEquiv (j, k))
    rw [truthful, response]
    unfold existentialProgram width
    simp only [Equiv.symm_apply_apply]
    rw [show (finProdFinEquiv.symm (finProdFinEquiv (j, k))).2 = k from
      congrArg Prod.snd ((finProdFinEquiv (m := 9) (n := outer + 3)).symm_apply_apply (j, k))]
    exact restricted_parity verify circuit hc (tape j k)
  apply Bool.eq_iff_iff.mpr
  simp only [existentialProgram, batchOutput, batchQueries, widthQueries, List.any_eq_true, List.mem_flatMap, List.mem_ofFn, id_eq]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, hi⟩
    obtain ⟨⟨j, k⟩, rfl⟩ := (finProdFinEquiv (m := 9) (n := outer + 3)).surjective i
    exact ⟨_, ⟨tape j, ⟨j, rfl⟩, ⟨k, rfl⟩⟩, (slot j k).symm ▸ hi⟩
  · rintro ⟨_, ⟨_, ⟨j, rfl⟩, ⟨k, rfl⟩⟩, hk⟩
    exact ⟨_, ⟨finProdFinEquiv (j, k), rfl⟩, (slot j k).trans hk⟩

/-- A bounded existential quantifier over a parity-defined predicate has
one-sided randomized simulation by one larger parity witness count. -/
theorem existential_parity_lifting {outer leaf : Nat} (verify : Transcript outer → Transcript leaf → Bool) :
    ((∃ candidate, parityBit verify candidate = true) →
      3 * eventCount (BatchTape outer) (fun tape => existentialParity verify tape = false) ≤ Fintype.card (BatchTape outer)) ∧
    ((∀ candidate, parityBit verify candidate = false) → ∀ tape, existentialParity verify tape = false) := by
  obtain ⟨circuit, hc⟩ := predicate_representation (parityBit verify)
  obtain ⟨yes, no⟩ := randomized_raw_batch_isolation circuit
  simp_rw [hc] at yes no
  simp_rw [output_eq verify circuit hc]
  exact ⟨yes, no⟩

end NPOracle.TodaExistential
