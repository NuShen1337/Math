import Theoretical.Hierarchy.Advice.ParityBatchOneQuery
import Theoretical.Rank.EncodingConsumption

namespace NPOracle.ParityBatchOneQuery

open AdaptiveParityFlatten BinaryResidue ActualRankEncoding ThresholdEncoding UnboundedFormula

private theorem all_size {α : Type} {m : Nat} (arg : Fin m → UnboundedFormula α) :
    (UnboundedFormula.all arg).size = 1 + ∑ i, (arg i).size := by
  change 1 + ((List.finRange m).map fun i => (arg i).size).sum = _
  rw [← List.ofFn_eq_map, List.sum_ofFn]

private theorem any_size {α : Type} {m : Nat} (arg : Fin m → UnboundedFormula α) :
    (UnboundedFormula.any arg).size = 1 + ∑ i, (arg i).size := by
  change 1 + ((List.finRange m).map fun i => (arg i).size).sum = _
  rw [← List.ofFn_eq_map, List.sum_ofFn]

theorem trace_formula_size {n : Nat} (circuit : BooleanCircuit n) :
    (validTraceFormula circuit).size = 3 + 7 * circuit.gateCount + 2 * circuit.formulaNodes := by
  simp only [validTraceFormula, size_both, size_input, all_size, size_agree, rename_inputs_size]
  have fmt (i : Fin circuit.gateCount) : 5 + 2 * 1 + 2 * (circuit.gate i).size = 7 + 2 * (circuit.gate i).size := rfl
  simp only [fmt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have hn : circuit.formulaNodes = ∑ i, (circuit.gate i).size := by
    rw [BooleanCircuit.formulaNodes, ← List.ofFn_eq_map, List.sum_ofFn]
  change 1 + (1 + (1 + (circuit.gateCount * 7 + 2 * (∑ i, (circuit.gate i).size)))) = _
  rw [hn]
  ring

private theorem selector_formula_size {q : Nat} (batch : Batch q) (i : Fin q) :
    (selectorFormula batch i).size = 10 + (validTraceFormula (batch i).2).size + 2 * traceWidth batch i := by
  simp only [selectorFormula, size_either, size_both, size_input, size_neg, rename_inputs_size, all_size,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change 1 + (1 + (1 + (validTraceFormula (batch i).2).size) +
    (1 + (2 + (1 + (2 + (1 + traceWidth batch i * 2)))))) = _
  ring

private theorem decoded_cost {q : Nat} (raw : Fin q → List Bool) (limit : Nat) (i : Fin q)
    (h : (raw i).length ≤ limit) :
    traceWidth (decodeBatch raw) i ≤ limit + 1 ∧ ((decodeBatch raw i).2).gateCount ≤ limit + 1 ∧
      ((decodeBatch raw i).2).formulaNodes ≤ limit + 1 := by
  unfold traceWidth decodeBatch
  cases hr : readParityCircuit (raw i) with
  | none =>
    change 1 ≤ limit + 1 ∧ 1 ≤ limit + 1 ∧ 1 ≤ limit + 1
    exact ⟨by omega, by omega, by omega⟩
  | some query =>
    obtain ⟨n, circuit⟩ := query
    rw [← encode_parity_circuit_of_read hr] at h
    have hn := circuit_nodes_le_encoding circuit
    simp only [encodeParityCircuit, encodeCircuit, List.length_append, unary_length] at h hn
    change n + circuit.gateCount ≤ limit + 1 ∧ circuit.gateCount ≤ limit + 1 ∧ circuit.formulaNodes ≤ limit + 1
    omega

/-- Collapsing a multiquery batch grows the output only polynomially in
the number of queries and their maximal word length. -/
theorem compress_words_length {q : Nat} (raw : Fin q → List Bool) (limit : Nat)
    (h : ∀ i, (raw i).length ≤ limit) :
    let M := q * (limit + 3)
    (compressWords raw).length ≤ 2 * M + 4 + (5 + M) * (3 + q * (14 + 11 * (limit + 1))) := by
  let batch := decodeBatch raw
  have all (i : Fin q) := decoded_cost raw limit i (h i)
  have width : flatWidth batch ≤ q * (limit + 3) := by
    have bound := bit_positions_bound (traceWidth batch) (limit + 1) (fun i => (all i).1)
    rw [Fintype.card_congr (flatIndices batch), Fintype.card_fin] at bound
    exact bound
  have sc (i : Fin q) : (selectorFormula batch i).size ≤ 13 + 11 * (limit + 1) := by
    obtain ⟨hw, hg, hn⟩ := all i
    change traceWidth batch i ≤ limit + 1 at hw
    change (batch i).2.gateCount ≤ limit + 1 at hg
    change (batch i).2.formulaNodes ≤ limit + 1 at hn
    rw [selector_formula_size, trace_formula_size]
    omega
  have size : (flatFormula batch).size ≤ 3 + q * (14 + 11 * (limit + 1)) := by
    have hsum : ∑ i, (selectorFormula batch i).size ≤ q * (13 + 11 * (limit + 1)) := by
      calc
        _ ≤ ∑ _ : Fin q, (13 + 11 * (limit + 1)) := Finset.sum_le_sum fun i _ => sc i
        _ = _ := by simp
    simp only [flatFormula, size_both, any_size, size_input, all_size, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.mul_one]
    change 1 + ((1 + q) + (1 + ∑ i, (selectorFormula batch i).size)) ≤ _
    rw [show 14 + 11 * (limit + 1) = (13 + 11 * (limit + 1)) + 1 by omega, Nat.mul_add, Nat.mul_one]
    omega
  let M := q * (limit + 3)
  have encoding : (compressWords raw).length = flatWidth batch + 1 +
      (flatWidth batch + 3 + (encodeFormula ((flatFormula batch).renameInputs (flatIndices batch))).length) := by
    change (encodeParityCircuit ⟨flatWidth batch, flatCircuit batch⟩).length = _
    simp only [flatCircuit, encodeParityCircuit, List.length_append, unary_length, encodeOfFormula_length]
  have formula := (formula_lengths ((flatFormula batch).renameInputs (flatIndices batch))).2
  rw [rename_inputs_size] at formula
  have fb := (Nat.le_succ _).trans (formula.trans (Nat.mul_le_mul (Nat.add_le_add_left width 5) size))
  rw [encoding]
  change flatWidth batch + 1 + (flatWidth batch + 3 + _) ≤ 2 * M + 4 + (5 + M) * (3 + q * (14 + 11 * (limit + 1)))
  change _ ≤ (5 + M) * (3 + q * (14 + 11 * (limit + 1))) at fb
  change flatWidth batch ≤ M at width
  omega

end NPOracle.ParityBatchOneQuery
