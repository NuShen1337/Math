import Theoretical.Hierarchy.Field.ResidueLookupTMModel
import Theoretical.Hierarchy.Field.BinaryResidueCircuit
import Theoretical.Machines.Circuits.CircuitEvalTM
import Theoretical.Machines.Circuits.UnboundedFormula

namespace NPOracle.BinaryResidue

open BinaryIrreducible LocalArithmetization.CoordinateCircuit StateTransition

private theorem exact_pattern_eval {n : Nat} (expected input : Fin n → Bool) :
    (exactPattern expected).eval input = true ↔ expected = input := by
  rw [exactPattern, UnboundedFormula.eval_all]
  constructor
  · intro he
    funext i
    have hi := he i
    cases hp : expected i <;> cases hx : input i <;> simp_all
  · rintro rfl i
    cases hp : expected i <;> simp [hp]

theorem lookup_circuit_eval {n : Nat} (rule : (Fin n → Bool) → Bool) (input : Fin n → Bool) :
    (lookupCircuit rule).eval input = rule input := by
  rw [lookupCircuit, BooleanCircuit.eval_ofFormula]
  apply Bool.eq_iff_iff.mpr
  rw [lookupFormula, anyList, UnboundedFormula.eval_any]
  let tables := (coefficientVectors n).map fun v =>
    if rule (vectorCode n v) then exactPattern (vectorCode n v) else .literal false
  constructor
  · rintro ⟨i, hi⟩
    have hm : tables[i.val] ∈ tables := List.getElem_mem i.isLt
    obtain ⟨v, _, hv⟩ := List.mem_map.mp hm
    change tables[i.val].eval input = true at hi
    rw [← hv] at hi
    cases hp : rule (vectorCode n v) with
    | false => simp [hp] at hi
    | true =>
      have he := (exact_pattern_eval (vectorCode n v) input).mp (by simpa [hp] using hi)
      rwa [← he]
  · intro htrue
    let v := (vectorCode n).symm input
    have he : vectorCode n v = input := (vectorCode n).apply_symm_apply input
    have hmem : exactPattern input ∈ tables := List.mem_map.mpr
      ⟨v, coefficient_vectors_complete n v, by simp [he, htrue]⟩
    obtain ⟨i, hi, hi'⟩ := List.getElem_of_mem hmem
    refine ⟨⟨i, hi⟩, ?_⟩
    change tables[i].eval input = true
    rw [hi']
    exact (exact_pattern_eval input input).mpr rfl

private theorem exact_pattern_size {n : Nat} (expected : Fin n → Bool) :
    (exactPattern expected).size ≤ 1 + 2 * n := by
  have hs : (exactPattern expected).size ≤ 1 + n * 2 := by
    apply UnboundedFormula.size_all_le
    intro i
    cases expected i <;> simp
  omega

theorem lookup_circuit_nodes {n : Nat} (rule : (Fin n → Bool) → Bool) :
    (lookupCircuit rule).formulaNodes ≤ lookupNodeBound n := by
  simp only [lookupCircuit, BooleanCircuit.formulaNodes, BooleanCircuit.ofFormula, List.finRange_succ]
  change (lookupFormula rule).size ≤ lookupNodeBound n
  let tables := (coefficientVectors n).map fun v =>
    if rule (vectorCode n v) then exactPattern (vectorCode n v) else .literal false
  have hcard : tables.length = 2 ^ n := by
    simpa only [tables, candidates, List.length_map] using candidates_length n
  change (anyList tables).size ≤ _
  rw [lookupNodeBound, ← hcard]
  apply UnboundedFormula.size_any_le
  intro i
  have hm : tables[i.val] ∈ tables := List.getElem_mem i.isLt
  obtain ⟨v, _, hv⟩ := List.mem_map.mp hm
  rw [← hv]
  split
  · exact exact_pattern_size _
  · simp

/-- The existing finite TM₂ evaluates a prepared lookup circuit within
an explicit bound. This counts actual instructions of the evaluator. -/
theorem lookup_circuit_tm_clock {n : Nat} (rule : (Fin n → Bool) → Bool) (input : Fin n → Bool)
    (rest : List CircuitEvalTM.Token) (results : List Bool) :
    Nonempty (EvalsToInTime CircuitEvalTM.machine.step
      (CircuitEvalTM.ready (CircuitEvalTM.encodedCircuit (lookupCircuit rule) input ++ rest) [] results)
      (some (CircuitEvalTM.ready rest [] (rule input :: results))) (lookupClock n)) := by
  obtain ⟨run⟩ := CircuitEvalTM.execute_encoded_circuit (lookupCircuit rule) input rest results
  rw [lookup_circuit_eval] at run
  refine ⟨⟨run.toEvalsTo, run.steps_le_m.trans ?_⟩⟩
  have hsize := lookup_circuit_nodes rule
  have hgate : (lookupCircuit rule).gateCount = 1 := rfl
  rw [lookupClock, CircuitEvalTM.circuitTime, hgate]
  gcongr

/-- A coordinate of field multiplication runs on the real finite TM₂
evaluator using a Boolean circuit built from the executable residue rule. -/
theorem multiply_bit_tm_clock {h : Nat} (modulus a b : Coefficients h) (i : Fin h)
    (rest : List CircuitEvalTM.Token) (results : List Bool) :
    Nonempty (EvalsToInTime CircuitEvalTM.machine.step
      (CircuitEvalTM.ready (CircuitEvalTM.encodedCircuit (multiplyBitCircuit modulus i)
        (Fin.append (vectorCode h a) (vectorCode h b)) ++ rest) [] results)
      (some (CircuitEvalTM.ready rest [] (coefficientBit (multiply modulus a b i) :: results))) (lookupClock (h + h))) := by
  unfold multiplyBitCircuit
  have ha : (fun j => (Fin.append (vectorCode h a) (vectorCode h b)) (j.castAdd h)) = vectorCode h a := by
    funext j
    exact Fin.append_left _ _ _
  have hb : (fun j => (Fin.append (vectorCode h a) (vectorCode h b)) (j.natAdd h)) = vectorCode h b := by
    funext j
    exact Fin.append_right _ _ _
  let rule (input : Fin (h + h) → Bool) := coefficientBit (multiply modulus
    ((vectorCode h).symm (fun j => input (j.castAdd h)))
    ((vectorCode h).symm (fun j => input (j.natAdd h))) i)
  have hr : rule (Fin.append (vectorCode h a) (vectorCode h b)) = coefficientBit (multiply modulus a b i) := by
    dsimp only [rule]
    rw [ha, hb, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simpa only [hr] using lookup_circuit_tm_clock rule (Fin.append (vectorCode h a) (vectorCode h b)) rest results

theorem inverse_bit_tm_clock {h : Nat} (modulus a : Coefficients h) (i : Fin h)
    (rest : List CircuitEvalTM.Token) (results : List Bool) :
    Nonempty (EvalsToInTime CircuitEvalTM.machine.step
      (CircuitEvalTM.ready (CircuitEvalTM.encodedCircuit (inverseBitCircuit modulus i) (vectorCode h a) ++ rest) [] results)
      (some (CircuitEvalTM.ready rest [] (coefficientBit (inverse modulus a i) :: results))) (lookupClock h)) := by
  unfold inverseBitCircuit
  let rule (input : Fin h → Bool) := coefficientBit (inverse modulus ((vectorCode h).symm input) i)
  have hr : rule (vectorCode h a) = coefficientBit (inverse modulus a i) := by
    dsimp only [rule]
    rw [Equiv.symm_apply_apply]
  simpa only [hr] using lookup_circuit_tm_clock rule (vectorCode h a) rest results

end NPOracle.BinaryResidue
