import Theoretical.Hierarchy.Advice.ParityIsolationCircuitModel
import Theoretical.Hierarchy.Advice.ParityIsolationBound
import Theoretical.Hierarchy.Advice.RawParityCircuitChecker
import Theoretical.Machines.Circuits.UnboundedFormula
import Theoretical.Machines.Circuits.BooleanCircuit

namespace NPOracle.ParityIsolation

private theorem field_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have h (i : Fin 2) : (ZMod.finEquiv 2) i = 0 ∨ (ZMod.finEquiv 2) i = 1 := by
    fin_cases i <;> decide
  simpa only [RingEquiv.apply_symm_apply] using h ((ZMod.finEquiv 2).symm a)

@[simp] private theorem bool_field (b : Bool) : boolBit (fieldBit b) = b := by cases b <;> decide

@[simp] private theorem field_bool (a : ZMod 2) : fieldBit (boolBit a) = a := by
  rcases field_cases a with rfl | rfl <;> decide

private theorem bit_xor (a b : Bool) : fieldBit (a ^^ b) = fieldBit a + fieldBit b := by
  cases a <;> cases b <;> decide

private theorem bit_mul (a : ZMod 2) (b : Bool) :
    fieldBit (if boolBit a then b else false) = a * fieldBit b := by
  rcases field_cases a with rfl | rfl <;> cases b <;> decide

private theorem extend_prefix {n : Nat} (circuit : BooleanCircuit n) (gate : UnboundedFormula (Fin (n + circuit.gateCount)))
    (x : Transcript n) (m : Nat) (hm : m ≤ circuit.gateCount) :
    (extend circuit gate).values x m (hm.trans (Nat.le_succ _)) = circuit.values x m hm := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [BooleanCircuit.values, BooleanCircuit.values, ih (Nat.le_of_succ_le hm)]
    have he : (extend circuit gate).gate ⟨m, hm.trans (Nat.le_succ _)⟩ = circuit.gate ⟨m, hm⟩ := by
      change Fin.lastCases (motive := fun i : Fin (circuit.gateCount + 1) => UnboundedFormula (Fin (n + i.val)))
        gate circuit.gate (Fin.castSucc (⟨m, hm⟩ : Fin circuit.gateCount)) = _
      rw [Fin.lastCases_castSucc]
    rw [he]

private theorem extend_values {n : Nat} (circuit : BooleanCircuit n) (gate : UnboundedFormula (Fin (n + circuit.gateCount)))
    (x : Transcript n) :
    (extend circuit gate).values x (circuit.gateCount + 1) le_rfl =
      Fin.snoc (circuit.values x circuit.gateCount le_rfl) (gate.eval (circuit.values x circuit.gateCount le_rfl)) := by
  change Fin.snoc (α := fun _ => Bool) ((extend circuit gate).values x circuit.gateCount (Nat.le_succ _))
    (((extend circuit gate).gate (Fin.last circuit.gateCount)).eval
      ((extend circuit gate).values x circuit.gateCount (Nat.le_succ _))) = _
  rw [extend_prefix circuit gate x _ le_rfl]
  have he : (extend circuit gate).gate (Fin.last circuit.gateCount) = gate := by
    change Fin.lastCases (motive := fun i : Fin (circuit.gateCount + 1) => UnboundedFormula (Fin (n + i.val)))
      gate circuit.gate (Fin.last circuit.gateCount) = gate
    rw [Fin.lastCases_last]
  rw [he]

private theorem extend_eval {n : Nat} (circuit : BooleanCircuit n) (gate : UnboundedFormula (Fin (n + circuit.gateCount)))
    (x : Transcript n) :
    (extend circuit gate).eval x = gate.eval (circuit.values x circuit.gateCount le_rfl) := by
  change (extend circuit gate).values x (circuit.gateCount + 1) le_rfl (Fin.last _) = _
  rw [extend_values, Fin.snoc_last]

private theorem accumulate_keeps {n : Nat} (row : Row n) (is : List (Fin n)) (circuit : BooleanCircuit n)
    (x : Transcript n) (wire : Fin (n + circuit.gateCount)) :
    (accumulate row is circuit).values x (accumulate row is circuit).gateCount le_rfl
      (wire.castLE (Nat.add_le_add_left (by rw [accumulate_gate_count]; omega) n)) =
      circuit.values x circuit.gateCount le_rfl wire := by
  induction is generalizing circuit with
  | nil => rfl
  | cons i is ih =>
    let term := if boolBit (row.1 i) then UnboundedFormula.input (i.castAdd circuit.gateCount) else .literal false
    let gate := UnboundedFormula.xor (.input circuit.output) term
    change (accumulate row is (extend circuit gate)).values x (accumulate row is (extend circuit gate)).gateCount le_rfl
      _ = _
    have h := ih (extend circuit gate) wire.castSucc
    refine h.trans ?_
    change (extend circuit gate).values x (circuit.gateCount + 1) le_rfl wire.castSucc = _
    simpa only [Fin.snoc_castSucc] using congrFun (extend_values circuit gate x) wire.castSucc

private theorem accumulate_eval {n : Nat} (row : Row n) (is : List (Fin n)) (circuit : BooleanCircuit n)
    (x : Transcript n) :
    fieldBit ((accumulate row is circuit).eval x) =
      fieldBit (circuit.eval x) + (is.map fun i => row.1 i * fieldBit (x i)).sum := by
  induction is generalizing circuit with
  | nil => simp [accumulate]
  | cons i is ih =>
    let term := if boolBit (row.1 i) then UnboundedFormula.input (i.castAdd circuit.gateCount) else .literal false
    let gate := UnboundedFormula.xor (.input circuit.output) term
    change fieldBit ((accumulate row is (extend circuit gate)).eval x) = _
    rw [ih, extend_eval, UnboundedFormula.eval_xor, UnboundedFormula.eval_input, bit_xor]
    have hterm : term.eval (circuit.values x circuit.gateCount le_rfl) =
        if boolBit (row.1 i) then x i else false := by
      unfold term
      split
      · exact (circuit.values_run x).1 i
      · rfl
    rw [hterm, bit_mul, List.map_cons, List.sum_cons, add_assoc]
    rfl

private theorem row_value {n : Nat} (row : Row n) (circuit : BooleanCircuit n) (x : Transcript n) :
    fieldBit ((appendRow circuit row).eval x) = rowValue row (assignmentVector x) := by
  unfold appendRow
  rw [accumulate_eval, extend_eval, UnboundedFormula.eval_literal, field_bool, rowValue, add_comm, ← List.sum_ofFn]
  rw [List.ofFn_eq_map]
  rfl

private theorem restrict_row_eval {n : Nat} (row : Row n) (circuit : BooleanCircuit n) (x : Transcript n) :
    (restrictRow circuit row).eval x = true ↔ circuit.eval x = true ∧ rowValue row (assignmentVector x) = 0 := by
  unfold restrictRow
  rw [extend_eval, UnboundedFormula.eval_both, UnboundedFormula.eval_input, UnboundedFormula.eval_neg,
    UnboundedFormula.eval_input, Bool.and_eq_true]
  have hkeep : (appendRow circuit row).values x (appendRow circuit row).gateCount le_rfl
        (circuit.output.castLE (Nat.add_le_add_left (by rw [append_row_gate_count]; omega) n)) = circuit.eval x := by
    have outer := accumulate_keeps row (List.finRange n) (extend circuit (.literal (boolBit row.2))) x circuit.output.castSucc
    refine outer.trans ?_
    change (extend circuit (.literal (boolBit row.2))).values x (circuit.gateCount + 1) le_rfl circuit.output.castSucc =
      circuit.values x circuit.gateCount le_rfl circuit.output
    simpa only [Fin.snoc_castSucc] using congrFun (extend_values circuit (.literal (boolBit row.2)) x) circuit.output.castSucc
  rw [hkeep]
  change circuit.eval x = true ∧ (!(appendRow circuit row).eval x) = true ↔ _
  have hs : fieldBit ((appendRow circuit row).eval x) = rowValue row (assignmentVector x) := row_value row circuit x
  rw [← hs]
  cases (appendRow circuit row).eval x <;> simp [fieldBit]

private theorem restrict_rows_eval {n : Nat} (rows : List (Row n)) (circuit : BooleanCircuit n) (x : Transcript n) :
    (restrictRows rows circuit).eval x = true ↔
      circuit.eval x = true ∧ ∀ r ∈ rows, rowValue r (assignmentVector x) = 0 := by
  induction rows generalizing circuit with
  | nil => simp [restrictRows]
  | cons row rest ih =>
    simp only [restrictRows, ih, restrict_row_eval, List.forall_mem_cons]
    exact and_assoc

/-- The emitted circuit accepts exactly the original witnesses in the zero
bucket. New wires hold intermediate results and add no witness choices. -/
theorem restrict_hash_eval {n k : Nat} (circuit : BooleanCircuit n) (tape : Tape n k) (x : Transcript n) :
    (restrictHash circuit tape).eval x = true ↔ circuit.eval x = true ∧ hashValue tape (assignmentVector x) = 0 := by
  simp only [restrictHash, restrict_rows_eval, List.forall_mem_ofFn_iff]
  exact and_congr_right fun _ => (funext_iff (f := hashValue tape (assignmentVector x)) (g := 0)).symm

private def assignmentEquiv (n : Nat) : Transcript n ≃ Vector n where
  toFun := assignmentVector
  invFun v i := boolBit (v i)
  left_inv x := funext fun i => bool_field (x i)
  right_inv v := funext fun i => field_bool (v i)

private theorem mem_accepting {n : Nat} (circuit : BooleanCircuit n) (v : Vector n) :
    v ∈ witnessSet circuit ↔ circuit.eval (fun i => boolBit (v i)) = true := by
  simp only [witnessSet, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem mem_survivor {n k : Nat} (circuit : BooleanCircuit n) (tape : Tape n k) (x : Transcript n) :
    assignmentVector x ∈ survivors (witnessSet circuit) tape ↔ (restrictHash circuit tape).eval x = true := by
  rw [restrict_hash_eval, survivors, Finset.mem_filter, mem_accepting]
  have hx : (fun i => boolBit (assignmentVector x i)) = x := (assignmentEquiv n).left_inv x
  rw [hx]

theorem accepting_count {n k : Nat} (circuit : BooleanCircuit n) (tape : Tape n k) :
    eventCount (Transcript n) (fun x => (restrictHash circuit tape).eval x = true) =
      (survivors (witnessSet circuit) tape).card := by
  let e := assignmentEquiv n
  let f : {x : Transcript n // (restrictHash circuit tape).eval x = true} ≃
      ↥(survivors (witnessSet circuit) tape) :=
    { toFun := fun x => ⟨e x.val, (mem_survivor circuit tape x.val).mpr x.property⟩
      invFun := fun v => ⟨e.symm v.val, (mem_survivor circuit tape (e.symm v.val)).mp (by
      change e (e.symm v.val) ∈ survivors (witnessSet circuit) tape
      rw [e.apply_symm_apply]
      exact v.property)⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun v => Subtype.ext (e.apply_symm_apply v.val) }
  rw [eventCount_card, Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem count_indicator {A : Type} [Fintype A] (P : A → Prop) :
    (∑ x : A, indicator (P x) (1 : Nat)) = eventCount A P := by
  classical
  unfold eventCount indicator
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

/-- The literal raw query gives the parity of the exact number of surviving
original assignments, including the empty and singleton cases. -/
theorem isolation_query_parity {n k : Nat} (circuit : BooleanCircuit n) (tape : Tape n k) :
    BinaryResidue.wordCircuitParity (isolationQuery circuit tape) = ((survivors (witnessSet circuit) tape).card % 2 == 1) := by
  rw [isolationQuery, BinaryResidue.wordCircuitParity, BinaryResidue.read_parity_circuit_encode]
  change ((∑ x : Transcript n, indicator ((restrictHash circuit tape).eval x = true) 1) % 2 == 1) = _
  rw [count_indicator, accepting_count]

/-- If an input circuit is satisfiable, some bounded width yields a YES
answer to the actual parity query on at least one eighth of its tapes.
For an unsatisfiable circuit every such raw query receives NO. -/
theorem one_sided_raw_isolation {n : Nat} (circuit : BooleanCircuit n) :
    ((∃ x : Transcript n, circuit.eval x = true) →
      ∃ k ≤ n + 2, Fintype.card (Tape n k) ≤ 8 * eventCount (Tape n k)
        (fun tape => BinaryResidue.wordCircuitParity (isolationQuery circuit tape) = true)) ∧
    ((∀ x : Transcript n, circuit.eval x = false) → ∀ k (tape : Tape n k),
      BinaryResidue.wordCircuitParity (isolationQuery circuit tape) = false) := by
  constructor
  · rintro ⟨x, hx⟩
    have hmem : assignmentVector x ∈ witnessSet circuit := (mem_accepting _ _).mpr (by
      change circuit.eval ((assignmentEquiv n).symm ((assignmentEquiv n) x)) = true
      rw [Equiv.symm_apply_apply, hx])
    obtain ⟨k, hk, hgood⟩ := exists_isolation_width (witnessSet circuit) ⟨_, hmem⟩
    refine ⟨k, hk, hgood.trans (Nat.mul_le_mul_left 8 (eventCount_mono (fun tape he => ?_)))⟩
    rw [isolation_query_parity, he]
    decide
  · intro hno k tape
    have hempty : witnessSet circuit = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun v hv => by
      have hr := (mem_accepting circuit v).mp hv
      simp [hno] at hr)
    rw [isolation_query_parity, hempty]
    rfl

end NPOracle.ParityIsolation
