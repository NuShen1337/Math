import Theoretical.Hierarchy.Advice.RawParityFixedTopologyModel
import Theoretical.Hierarchy.Advice.RawParityWitnessVerifierTM
import Theoretical.Machines.Core.TM2ClockCircuit
import Theoretical.Hierarchy.Field.GateArithmetization
import Theoretical.Hierarchy.Advice.BoundedFanInCompiler

open scoped BigOperators

namespace NPOracle.RawParityWitnessVerifierTM

open Turing BoundedTM2 BinaryResidue LocalArithmetization LocalArithmetization.BoundedFanInCompiler

private theorem input_cell_rep {n cap : Nat} (wire : Fin n → Fin (n + n)) (input : Transcript (n + n))
    (bits : Fin n → Bool) (agree : ∀ i, input (wire i) = bits i) (i : Fin cap) (value : Option Bool) :
    (inputCell wire i value).eval input = decide (encodeTape cap (List.ofFn bits) i = value) := by
  by_cases h : i.val < n
  · have he : encodeTape cap (List.ofFn bits) i = some (bits ⟨i.val, h⟩) := by
      unfold encodeTape
      rw [List.getElem?_eq_getElem (by simpa using h), List.getElem_ofFn]
    rw [inputCell, dite_eq_left h, he]
    cases value with
    | none => rfl
    | some b => cases b <;> cases hbit : bits ⟨i.val, h⟩ <;> simp [agree, hbit]
  · have he : encodeTape cap (List.ofFn bits) i = none := by
      unfold encodeTape
      apply List.getElem?_eq_none
      simpa using Nat.le_of_not_gt h
    rw [inputCell, dite_eq_right h, he]
    cases value <;> rfl

private theorem initial_form_rep (word : List Bool) (witness : Fin word.length → Bool) :
    (initialForm word.length).Represents (Fin.append word.get witness)
      (encode (capacity word.length) (start word (List.ofFn witness))) := by
  refine ⟨fun _ => rfl, fun _ => rfl, ?_⟩
  intro k i value
  cases k with
  | prepare k =>
    cases k with
    | word =>
      have h := input_cell_rep (fun j : Fin word.length => j.castAdd word.length) (Fin.append word.get witness)
        word.get (Fin.append_left _ _) i value
      rw [List.ofFn_get] at h
      exact h
    | witness =>
      exact input_cell_rep (fun j : Fin word.length => j.natAdd word.length) (Fin.append word.get witness)
        witness (Fin.append_right _ _) i value
    | count | reversed => rfl
  | evaluate _ => rfl

theorem initial_form_size (n : Nat) : (initialForm n).SizeBound 2 := by
  refine ⟨fun _ => Nat.le_succ 1, fun _ => Nat.le_succ 1, ?_⟩
  intro k i value
  have h (w : Fin n → Fin (n + n)) (v : Option Bool) : (inputCell w i v).size ≤ 2 := by
    unfold inputCell
    split
    · cases v with
      | none => exact Nat.le_succ 1
      | some b => cases b <;> simp [UnboundedFormula.size]
    · exact Nat.le_succ 1
  cases k with
  | prepare k =>
    cases k with
    | word => exact h _ value
    | witness => exact h _ value
    | count | reversed => exact Nat.le_succ 1
  | evaluate _ => exact Nat.le_succ 1

/-- For each word length, a single circuit handles every source input and
every witness. The circuit evaluates the actual deterministic verifier. -/
theorem parity_circuit_eval (word : List Bool) (witness : Fin word.length → Bool) :
    (parityCircuit word.length).eval (Fin.append word.get witness) = rawParityWitness word witness := by
  obtain ⟨finish, hhalt, hbit, ⟨run⟩⟩ := run_raw_parity_witness word witness
  have hcap : 0 < capacity word.length := by unfold capacity; omega
  have hspace : word.length + timeBound word.length * machinePushBound machine ≤ capacity word.length :=
    Nat.le_succ _
  have hinitial (k : Stack) : ((start word (List.ofFn witness)).stk k).length ≤ word.length := by
    cases k with
    | prepare k =>
      cases k with
      | word => exact Nat.le_refl _
      | witness => exact List.length_ofFn.le
      | count | reversed => exact Nat.zero_le _
    | evaluate k => simp [start]
  let : Enumeration machine.K := inferInstanceAs (Enumeration Stack)
  let : Enumeration machine.Λ := inferInstanceAs (Enumeration Label)
  let : Enumeration machine.σ := inferInstanceAs (Enumeration Register)
  let : DecidableEq machine.Λ := inferInstanceAs (DecidableEq Label)
  let : DecidableEq machine.σ := inferInstanceAs (DecidableEq Register)
  let : ∀ k, Enumeration (machine.Γ k) := alphabetEnumeration
  let : ∀ k, DecidableEq (machine.Γ k) := alphabetDecidableEq
  have he := clock_circuit_eval_timed machine (initialForm word.length) (Fin.append word.get witness) _ finish
    word.length hcap hspace hinitial (initial_form_rep word witness) hhalt run (outputBit word.length)
  change (parityCircuit word.length).eval (Fin.append word.get witness) = _ at he
  rw [he]
  change decide (((finish.stk (.evaluate .results))[0]?) = some true) = _
  rw [hbit]
  cases rawParityWitness word witness <;> rfl

theorem parity_gate_circuit_eval (word : List Bool) (witness : Fin word.length → Bool) :
    (parityGateCircuit word.length).toCircuit.eval (Fin.append word.get witness) = rawParityWitness word witness :=
  (lower_circuit_eval _ _).trans (parity_circuit_eval word witness)

theorem parity_circuit_size (n : Nat) : (parityCircuit n).formulaNodes ≤ parityCircuitNodeBound n :=
  clock_circuit_size _ _ _ 2 (initial_form_size n) _

theorem parity_gate_circuit_size (n : Nat) : (parityGateCircuit n).gateCount ≤ 3 * parityCircuitNodeBound n :=
  (lower_circuit_gate_count _).trans (Nat.mul_le_mul_left _ (parity_circuit_size n))

private theorem witness_count_eq_sum (word : List Bool) :
    rawParityWitnessCount word = ∑ v : Fin word.length → Bool, LocalArithmetization.bit (rawParityWitness word v) := by
  classical
  unfold rawParityWitnessCount eventCount
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro witness _
  split
  next h => simp [h, LocalArithmetization.bit]
  next h => simp [Bool.eq_false_iff.mpr h, LocalArithmetization.bit]

theorem parity_gate_boolean_witness_count (word : List Bool) :
    acceptedTailCount (parityGateCircuit word.length).constraints (List.ofFn word.get)
      (word.length + (parityGateCircuit word.length).gateCount) = rawParityWitnessCount word := by
  rw [GateCircuit.accepted_wire_count, witness_count_eq_sum]
  simp only [parity_gate_circuit_eval]

/-- The characteristic-two extension built from the common topology
restricts to the raw parity language on every Boolean source input. -/
theorem fixed_topology_parity_extension {F : Type} [Field F] [CharP F 2] (word : List Bool) :
    SumCheck.partialSum (traceValue (parityGateCircuit word.length).constraints)
      ((List.ofFn word.get).map (LocalArithmetization.bit (R := F)))
      (word.length + (parityGateCircuit word.length).gateCount) = LocalArithmetization.bit (wordCircuitParity word) := by
  rw [GateCircuit.circuit_accepting_parity]
  simp only [parity_gate_circuit_eval, ← witness_count_eq_sum, raw_parity_witness_parity]

end NPOracle.RawParityWitnessVerifierTM
