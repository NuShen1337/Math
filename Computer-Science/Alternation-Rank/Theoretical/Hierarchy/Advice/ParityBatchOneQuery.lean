import Theoretical.Hierarchy.Advice.ParityBatchOneQueryModel
import Theoretical.Hierarchy.Advice.AdaptiveParityBits
import Theoretical.Hierarchy.Advice.RawParityCircuitChecker
import Theoretical.Hierarchy.Field.ResidueInterpolationTM
import Theoretical.Machines.Circuits.UnboundedFormula
import Theoretical.Machines.Circuits.BooleanCircuit

namespace NPOracle.ParityBatchOneQuery

open AdaptiveParityFlatten BinaryResidue LocalArithmetization.CoordinateCircuit UnboundedFormula

private theorem accepting_indicator {A : Type} [Fintype A] (P : A → Prop) :
    (∑ x : A, indicator (P x) (1 : Nat)) = eventCount A P := by
  classical
  unfold eventCount indicator
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

theorem trace_formula_correct {n : Nat} (C : BooleanCircuit n) (v : Transcript (n + C.gateCount)) :
    (validTraceFormula C).eval v = true ↔ v C.output = true ∧ C.Runs (fun i => v (i.castAdd C.gateCount)) v := by
  simp only [validTraceFormula, eval_both, Bool.and_eq_true, eval_input, eval_all, eval_agree,
    rename_inputs_eval, BooleanCircuit.Runs, implies_true, true_and]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  change (!(v (i.natAdd n) ^^ (C.gate i).eval (fun j => v (j.castLE (Nat.add_le_add_left i.isLt.le n))))) = true ↔
    v (i.natAdd n) = (C.gate i).eval (fun j => v (j.castLE (Nat.add_le_add_left i.isLt.le n)))
  generalize v (i.natAdd n) = result
  generalize (C.gate i).eval (fun j => v (j.castLE (Nat.add_le_add_left i.isLt.le n))) = indicated
  cases result <;> cases indicated <;> decide

theorem trace_count {n : Nat} (C : BooleanCircuit n) :
    eventCount (Transcript (n + C.gateCount)) (fun v => (validTraceFormula C).eval v = true) =
      eventCount (Transcript n) (fun x => C.eval x = true) := by
  let e : {v : Transcript (n + C.gateCount) // (validTraceFormula C).eval v = true} ≃
      {x : Transcript n // C.eval x = true} :=
    { toFun := fun v => ⟨fun i => v.val (i.castAdd C.gateCount), by
        have ⟨hv, hr⟩ := (trace_formula_correct C v.val).mp v.property
        have h := C.runs_unique (fun i => v.val (i.castAdd C.gateCount)) (C.values_run _) hr
        unfold BooleanCircuit.eval
        rw [h]
        exact hv⟩
      invFun := fun x => ⟨C.values x.val C.gateCount le_rfl, by
        have h := C.values_run x.val
        refine (trace_formula_correct C _).mpr ⟨x.property, ?_⟩
        rw [show (fun i => C.values x.val C.gateCount le_rfl (i.castAdd C.gateCount)) = x.val from funext h.1]
        exact h⟩
      left_inv := fun v => Subtype.ext (C.runs_unique _ (C.values_run _) ((trace_formula_correct C v.val).mp v.property).2)
      right_inv := fun x => Subtype.ext (funext (C.values_run x.val).1) }
  rw [eventCount_card, eventCount_card, Nat.card_congr e]

private theorem truthful_batch {q : Nat} (batch : Batch q) :
    truthfulReplies (batchProgram batch) = fun i => circuitParity (batch i).2 := by
  funext i
  have truthful := truthful_consistent (batchProgram batch) i
  rw [truthful]
  change ((eventCount (Transcript ((batch i).1 + (batch i).2.gateCount))
    (fun witness => (validTraceFormula (batch i).2).eval witness = true)) % 2 == 1) = circuitParity (batch i).2
  rw [trace_count, circuitParity, accepting_indicator]

private theorem selector_semantics {q : Nat} (batch : Batch q) (bits : BitPosition (traceWidth batch) → Bool) (i : Fin q) :
    (selectorFormula batch i).eval bits = true ↔
      blockCheck ((batchProgram batch).accepts i (past (decode bits).1 i)) ((decode bits).1 i) ((decode bits).2 i) = true := by
  change (selectorFormula batch i).eval bits = true ↔
    (if bits (.inr ⟨i, none⟩) then (validTraceFormula (batch i).2).eval (fun j => bits (.inr ⟨i, some j⟩))
      else !(bits (.inl i)) && (List.ofFn fun j => bits (.inr ⟨i, some j⟩)).all (!·)) = true
  unfold selectorFormula
  rw [eval_either, eval_both, eval_both, eval_input, eval_neg, eval_input, rename_inputs_eval]
  cases bits (.inr ⟨i, none⟩)
  · simp only [Bool.false_eq_true, ite_false, Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or,
      eval_both, Bool.and_eq_true, eval_neg, eval_input, eval_all, List.all_eq_true, List.forall_mem_ofFn_iff]
  · simp only [ite_true, Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false]; rfl

private theorem flat_formula_semantics {q : Nat} (batch : Batch q) (bits : BitPosition (traceWidth batch) → Bool) :
    (flatFormula batch).eval bits = true ↔ checkBits (batchProgram batch) bits = true := by
  simp only [flatFormula, checkBits, eval_both, Bool.and_eq_true, eval_any, eval_input, eval_all,
    List.all_eq_true, List.forall_mem_ofFn_iff, id_eq]
  refine and_congr ?_ ?_
  · simp only [batchProgram, decode, List.any_eq_true, List.mem_ofFn, id_eq]
    exact ⟨fun ⟨i, hi⟩ => ⟨_, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, rfl⟩, hi⟩ => ⟨i, hi⟩⟩
  · exact forall_congr' (selector_semantics batch bits)

private theorem flat_circuit_count {q : Nat} (batch : Batch q) :
    eventCount (Transcript (flatWidth batch)) (fun bits => (flatCircuit batch).eval bits = true) =
      eventCount (BitPosition (traceWidth batch) → Bool) (fun bits => checkBits (batchProgram batch) bits = true) := by
  let e := Equiv.arrowCongr (flatIndices batch).symm (Equiv.refl Bool)
  have hm (x : Transcript (flatWidth batch)) :
      (flatCircuit batch).eval x = true ↔ checkBits (batchProgram batch) (e x) = true := by
    rw [flatCircuit, BooleanCircuit.eval_ofFormula, rename_inputs_eval]
    exact flat_formula_semantics batch (e x)
  let f : {v : Transcript (flatWidth batch) // (flatCircuit batch).eval v = true} ≃
      {v : BitPosition (traceWidth batch) → Bool // checkBits (batchProgram batch) v = true} :=
    { toFun := fun v => ⟨e v.val, (hm v.val).mp v.property⟩
      invFun := fun v => ⟨e.symm v.val, (hm _).mpr (by rw [e.apply_symm_apply]; exact v.property)⟩
      left_inv := fun v => Subtype.ext (e.symm_apply_apply v.val)
      right_inv := fun v => Subtype.ext (e.apply_symm_apply v.val) }
  rw [eventCount_card, eventCount_card, Nat.card_congr f]

/-- Any given batch of Boolean circuits has a single executable raw parity
query whose answer is the OR of the original parity bits. The additional
trace wires have one accepting extension per original accepting witness. -/
theorem compressed_query_exact {q : Nat} (batch : Batch q) :
    wordCircuitParity (compressedQuery batch) = (List.ofFn fun i => circuitParity (batch i).2).any id := by
  rw [compressedQuery, wordCircuitParity, read_parity_circuit_encode]
  change ((∑ v : Transcript (flatWidth batch), indicator ((flatCircuit batch).eval v = true) 1) % 2 == 1) = _
  rw [accepting_indicator, flat_circuit_count, adaptive_parity_flatten_bits, truthful_batch]
  rfl

theorem compress_words_exact {q : Nat} (raw : Fin q → List Bool) :
    wordCircuitParity (compressWords raw) = (List.ofFn raw).any wordCircuitParity := by
  rw [compressWords, compressed_query_exact]
  have hi (i : Fin q) : circuitParity (decodeBatch raw i).2 = wordCircuitParity (raw i) := by
    unfold decodeBatch wordCircuitParity
    cases h : readParityCircuit (raw i)
    · change circuitParity (BooleanCircuit.constant 0 false) = false
      rw [circuitParity]
      simp [indicator]
    · rfl
  simp_rw [hi]
  change (List.ofFn (wordCircuitParity ∘ raw)).any id = _
  rw [← List.map_ofFn]
  simp only [List.any_map, Function.comp_def, id_eq]

end NPOracle.ParityBatchOneQuery
