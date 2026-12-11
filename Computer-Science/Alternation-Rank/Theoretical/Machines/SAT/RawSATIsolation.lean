import Theoretical.Machines.SAT.RawSATIsolationModel
import Theoretical.Machines.SAT.RawSATBatch
import Theoretical.Hierarchy.Advice.ParityIsolationResources
import Theoretical.Hierarchy.Advice.ParityIsolationCoins

namespace NPOracle.ParityIsolation

open SATQueryCertificate BatchAdvice BinaryResidue ThresholdEncoding ActualRankEncoding

private theorem normalized_sat_iff (word : List Bool) :
    (∃ x, (rawIsolationInput word).eval x = true) ↔ CircuitSATGeneratorTM.SAT word := by
  classical
  rw [← circuit_sat_bit_true, rawIsolationInput, RawSATBatch.padded_circuit_sat_bit _ _ le_rfl, RawSATBatch.answerBit,
    decide_eq_true_eq]

/-- The source is the actual raw SAT language. The reduction consumes
independent fair coins and all queries are literal words of the fixed
raw circuit parity language. Invalid raw SAT words are rejected. -/
theorem randomized_raw_sat_to_parity (word : List Bool) :
    (CircuitSATGeneratorTM.SAT word →
      3 * eventCount (Coin word.length → Bool) (fun tape => rawIsolationAnswer word tape wordCircuitParity = false) ≤
        2 ^ Fintype.card (Coin word.length)) ∧
    (¬CircuitSATGeneratorTM.SAT word → ∀ tape : Coin word.length → Bool,
      rawIsolationAnswer word tape wordCircuitParity = false) := by
  obtain ⟨yes, no⟩ := randomized_fair_raw_batch_isolation (rawIsolationInput word)
  refine ⟨fun hsat => yes ((normalized_sat_iff word).mpr hsat), fun hunsat tape => no ?_ tape⟩
  intro x
  cases he : (rawIsolationInput word).eval x with
  | false => rfl
  | true => exact False.elim (hunsat ((normalized_sat_iff word).mp ⟨x, he⟩))

private theorem normalized_encoding_length (word : List Bool) :
    (encodeParityCircuit ⟨word.length, rawIsolationInput word⟩).length ≤ (word.length + 7) ^ 2 := by
  unfold rawIsolationInput RawSATBatch.paddedCircuit
  cases hr : read word with
  | none =>
    change (encodeParityCircuit ⟨word.length, BooleanCircuit.constant word.length false⟩).length ≤ _
    simp only [encodeParityCircuit, List.length_append, unary_length, BooleanCircuit.constant, encodeOfFormula_length]
    change word.length + 1 + (word.length + 3 + 3) ≤ _
    nlinarith only [Nat.zero_le word.length, Nat.zero_le (word.length ^ 2)]
  | some query =>
    have hraw := congrArg List.length (read_exact hr)
    simp only [encode, List.length_append, unary_length] at hraw
    have hwide : query.width ≤ word.length := by omega
    change (encodeParityCircuit ⟨word.length, if h : query.width ≤ word.length then
      BooleanCircuit.ofFormula (query.formula.renameInputs (fun i => i.castLE h)) else
      BooleanCircuit.constant word.length false⟩).length ≤ _
    rw [dite_eq_left hwide]
    simp only [encodeParityCircuit, List.length_append, unary_length, encodeOfFormula_length]
    have hlength := (formula_lengths (query.formula.renameInputs (fun i => i.castLE hwide))).2
    rw [UnboundedFormula.rename_inputs_size] at hlength
    have hnodes : query.formula.size ≤ word.length := by
      have hp := (formula_lengths query.formula).1
      omega
    have hsize := hlength.trans (Nat.mul_le_mul_left _ hnodes)
    nlinarith only [hsize, Nat.zero_le word.length, Nat.zero_le (word.length ^ 2)]

private theorem query_size_monotone : Monotone querySizeBound := by
  intro a b hab
  unfold querySizeBound
  have square : (a + 2) ^ 2 ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) _
  have times : 2 * a ≤ 2 * b := Nat.mul_le_mul_left _ hab
  refine Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) ?_)
  exact Nat.add_le_add hab (Nat.mul_le_mul_left _ square)

theorem raw_sat_to_parity_resources (word : List Bool) (tape : Coin word.length → Bool) :
    (rawIsolationBatch word tape).length = 9 * (word.length + 3) ∧
      ∀ query ∈ rawIsolationBatch word tape, query.length ≤ querySizeBound ((word.length + 7) ^ 2) := by
  refine ⟨isolation_batch_query_count _ _, ?_⟩
  intro query hquery
  simp only [rawIsolationBatch, batchQueries, List.mem_flatMap, List.mem_ofFn, widthQueries] at hquery
  obtain ⟨rows, ⟨copy, rfl⟩, ⟨width, rfl⟩⟩ := hquery
  have limited : width.val ≤ word.length + 2 := by have := width.isLt; omega
  exact (isolation_query_length _ _ limited).trans (query_size_monotone (normalized_encoding_length word))

end NPOracle.ParityIsolation
