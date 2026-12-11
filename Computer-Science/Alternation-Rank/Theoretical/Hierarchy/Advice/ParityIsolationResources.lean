import Theoretical.Hierarchy.Advice.ParityIsolationBatch
import Theoretical.Rank.EncodingConsumption

namespace NPOracle.ParityIsolation

open ActualRankEncoding ThresholdEncoding BinaryResidue

private theorem extend_nodes {n : Nat} (C : BooleanCircuit n) (p : UnboundedFormula (Fin (n + C.gateCount))) :
    (extend C p).formulaNodes = C.formulaNodes + p.size := by
  unfold BooleanCircuit.formulaNodes
  change ((List.finRange (C.gateCount + 1)).map fun i =>
    (Fin.lastCases (motive := fun j : Fin (C.gateCount + 1) => UnboundedFormula (Fin (n + j.val))) p C.gate i).size).sum = _
  rw [List.finRange_succ_last, List.map_append, List.sum_append, List.map_map, List.map_singleton, List.sum_singleton]
  have old : ((fun i => (Fin.lastCases (motive := fun j : Fin (C.gateCount + 1) =>
      UnboundedFormula (Fin (n + j.val))) p C.gate i).size) ∘ Fin.castSucc) = fun i => (C.gate i).size := by
    funext i
    rw [Function.comp_apply, Fin.lastCases_castSucc]
  rw [old, Fin.lastCases_last]

private theorem count_xor {m : Nat} (a b : Fin m) :
    ((UnboundedFormula.input a).xor (.input b)).size = 9 := by
  simp [UnboundedFormula.xor, UnboundedFormula.either, UnboundedFormula.both, UnboundedFormula.size, List.finRange_succ]

private theorem count_xor_false {m : Nat} (a : Fin m) :
    ((UnboundedFormula.input a).xor (.literal false)).size = 9 := by
  simp [UnboundedFormula.xor, UnboundedFormula.either, UnboundedFormula.both, UnboundedFormula.size, List.finRange_succ]

private theorem count_conjoin_neg {m : Nat} (a b : Fin m) :
    ((UnboundedFormula.input a).both (.neg (.input b))).size = 4 := by
  simp [UnboundedFormula.both, UnboundedFormula.size, List.finRange_succ]

private theorem accumulate_nodes {n : Nat} (row : Row n) (positions : List (Fin n)) (circuit : BooleanCircuit n) :
    (accumulate row positions circuit).formulaNodes = circuit.formulaNodes + 9 * positions.length := by
  induction positions generalizing circuit with
  | nil => simp [accumulate]
  | cons i positions ih =>
    rw [accumulate, ih, extend_nodes]
    by_cases hi : boolBit (row.1 i) = true
    · simp only [ite_eq_left hi, count_xor, List.length_cons]; omega
    · simp only [ite_eq_right hi, count_xor_false, List.length_cons]; omega

private theorem restrict_row_nodes {n : Nat} (circuit : BooleanCircuit n) (row : Row n) :
    (restrictRow circuit row).formulaNodes = circuit.formulaNodes + (9 * n + 5) := by
  simp only [restrictRow, extend_nodes, count_conjoin_neg, appendRow, accumulate_nodes, List.length_finRange,
    UnboundedFormula.size]
  omega

private theorem restrict_rows_counts {n : Nat} (rows : List (Row n)) (circuit : BooleanCircuit n) :
    (restrictRows rows circuit).gateCount = circuit.gateCount + rows.length * (n + 2) ∧
      (restrictRows rows circuit).formulaNodes = circuit.formulaNodes + rows.length * (9 * n + 5) := by
  induction rows generalizing circuit with
  | nil => simp [restrictRows]
  | cons row rows ih =>
    obtain ⟨hg, hn⟩ := ih (restrictRow circuit row)
    have rowGates : (restrictRow circuit row).gateCount = circuit.gateCount + (n + 2) := by
      simp only [restrictRow, extend, append_row_gate_count]
      omega
    simp only [restrictRows, hg, hn, rowGates, restrict_row_nodes, List.length_cons, Nat.succ_mul]
    constructor <;> ac_rfl

theorem isolation_circuit_resources {n k : Nat} (circuit : BooleanCircuit n) (tape : Tape n k) :
    (restrictHash circuit tape).gateCount = circuit.gateCount + k * (n + 2) ∧
      (restrictHash circuit tape).formulaNodes = circuit.formulaNodes + k * (9 * n + 5) := by
  simpa only [restrictHash, List.length_ofFn] using restrict_rows_counts (List.ofFn tape) circuit

private theorem fields_length_upper {n : Nat} (C : BooleanCircuit n) :
    (encodeFields (fun i => encodeFormula (C.gate i))).length ≤ (5 + n + C.gateCount) * C.formulaNodes := by
  let scale := 5 + n + C.gateCount
  have each (i : Fin C.gateCount) : (encodeFormula (C.gate i)).length ≤ scale * (C.gate i).size :=
    ((Nat.le_succ _).trans (formula_lengths (C.gate i)).2).trans
      (Nat.mul_le_mul_right _ (by dsimp [scale]; omega))
  have sum (is : List (Fin C.gateCount)) :
      (is.flatMap (fun i => encodeFormula (C.gate i))).length ≤ scale * (is.map fun i => (C.gate i).size).sum := by
    induction is with
    | nil => simp
    | cons i is ih =>
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, Nat.mul_add]
      exact Nat.add_le_add (each i) ih
  exact sum _

private theorem raw_parity_length_upper {n : Nat} (C : BooleanCircuit n) :
    (encodeParityCircuit ⟨n, C⟩).length ≤ 2 * (n + C.gateCount) + 3 + (5 + n + C.gateCount) * C.formulaNodes := by
  have hwire := C.output.isLt
  have hfields := fields_length_upper C
  simp only [encodeParityCircuit, encodeCircuit, List.length_append, unary_length]
  omega

private theorem raw_parity_length_lower {n : Nat} (C : BooleanCircuit n) :
    n ≤ (encodeParityCircuit ⟨n, C⟩).length ∧ C.gateCount ≤ (encodeParityCircuit ⟨n, C⟩).length ∧
      C.formulaNodes ≤ (encodeParityCircuit ⟨n, C⟩).length := by
  have hn := circuit_nodes_le_encoding C
  rw [encodeCircuit, List.length_append, List.length_append, unary_length, unary_length] at hn
  simp only [encodeParityCircuit, encodeCircuit, List.length_append, unary_length]
  omega

/-- An explicit polynomial bound in the original standalone word length,
for every query emitted at one of the enumerated widths. -/
theorem isolation_query_length {n k : Nat} (C : BooleanCircuit n) (tape : Tape n k) (hk : k ≤ n + 2) :
    let L := (encodeParityCircuit ⟨n, C⟩).length
    (isolationQuery C tape).length ≤
      2 * (2 * L + (L + 2) ^ 2) + 3 + (5 + 2 * L + (L + 2) ^ 2) * (L + 9 * (L + 2) ^ 2) := by
  let L := (encodeParityCircuit ⟨n, C⟩).length
  obtain ⟨hn, hg, hs⟩ := raw_parity_length_lower C
  obtain ⟨count, nodes⟩ := isolation_circuit_resources C tape
  have hgate : n + (restrictHash C tape).gateCount ≤ 2 * L + (L + 2) ^ 2 := by
    rw [count, sq]
    have hproduct := Nat.mul_le_mul (hk.trans (Nat.add_le_add_right hn 2)) (Nat.add_le_add_right hn 2)
    change k * (n + 2) ≤ (L + 2) * (L + 2) at hproduct
    change n ≤ L at hn
    change C.gateCount ≤ L at hg
    omega
  have hnodes : (restrictHash C tape).formulaNodes ≤ L + 9 * (L + 2) ^ 2 := by
    rw [nodes, sq]
    have hk' := hk.trans (Nat.add_le_add_right hn 2)
    have hf : 9 * n + 5 ≤ 9 * (L + 2) := by change n ≤ L at hn; omega
    have hmul := Nat.mul_le_mul hk' hf
    rw [show (L + 2) * (9 * (L + 2)) = 9 * ((L + 2) * (L + 2)) by ac_rfl] at hmul
    exact Nat.add_le_add hs hmul
  have hscale : 5 + n + (restrictHash C tape).gateCount ≤ 5 + 2 * L + (L + 2) ^ 2 := by omega
  refine (raw_parity_length_upper (restrictHash C tape)).trans ?_
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hgate) 3)
    (Nat.mul_le_mul hscale hnodes)

theorem isolation_batch_query_count {n : Nat} (C : BooleanCircuit n) (tape : BatchTape n) :
    (batchQueries C tape).length = 9 * (n + 3) := by
  have count (tapes : List (WidthTape n)) : (tapes.flatMap (widthQueries C)).length = tapes.length * (n + 3) := by
    induction tapes with
    | nil => simp
    | cons first rest ih =>
      simp only [List.flatMap_cons, List.length_append, ih, widthQueries, List.length_ofFn, List.length_cons,
        Nat.add_mul, Nat.one_mul, Nat.add_comm]
  simpa only [batchQueries, List.length_ofFn] using count (List.ofFn tape)

end NPOracle.ParityIsolation
