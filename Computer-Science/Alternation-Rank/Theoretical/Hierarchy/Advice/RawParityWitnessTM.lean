import Theoretical.Hierarchy.Advice.RawParityWitnessTMModel
import Theoretical.Hierarchy.Advice.RawParityWitness
import Theoretical.Machines.Circuits.RawCircuitTM

namespace NPOracle.RawParityWitnessTM

open Turing StateTransition StackPhaseLink BinaryResidue LocalArithmetization.CoordinateCircuit

private theorem image_eq (s : ∀ k : Stack, List (Alphabet k)) (c : RawCircuitTM.Cfg) :
    image evaluation s c = ⟨some (c.l.elim .padding .evaluate), c.var, c.stk⟩ := by
  have h := place_agrees evaluation (fun _ _ he => he) s c.stk c.stk (fun _ => rfl)
    (fun k missing => False.elim (missing ⟨k, rfl⟩))
  unfold image
  rw [h]
  rfl

private theorem initial (input : List Bool) :
    image evaluation (fun _ => []) (initList RawCircuitTM.machine input) = initList machine input :=
  (image_eq _ (initList RawCircuitTM.machine input)).trans rfl

private theorem empty_padding (value : Bool) : machine.step (pending [] value) = some (haltList machine [value]) := by
  change TM2.step instructions _ = _
  simp [pending, RawCircuitTM.result, haltList, TM2.step, instructions, TM2.stepAux, machine]
  congr
  funext k
  cases k with
  | compiler k => cases k <;> rfl
  | _ => rfl

private theorem padding_step (bit value : Bool) (rest : List Bool) :
    machine.step (pending (bit :: rest) value) = some (pending rest (value && !bit)) := by
  change TM2.step instructions _ = _
  cases bit <;> simp [pending, RawCircuitTM.result, TM2.step, instructions, TM2.stepAux, jumpPadding]
  all_goals
    congr
    funext k
    cases k with
    | compiler k => cases k <;> rfl
    | _ => rfl

private theorem padding_run (padding : List Bool) (value : Bool) :
    Nonempty (EvalsToInTime machine.step (pending padding value)
      (some (haltList machine [value && padding.all (! ·)])) (padding.length + 1)) := by
  induction padding generalizing value with
  | nil =>
    simpa only [List.all_nil, Bool.and_true, List.length_nil, Nat.zero_add] using
      (⟨⟨⟨1, empty_padding value⟩, le_rfl⟩⟩ : Nonempty (EvalsToInTime machine.step (pending [] value)
        (some (haltList machine [value])) 1))
  | cons bit rest ih =>
    have first : EvalsToInTime machine.step (pending (bit :: rest) value) (some (pending rest (value && !bit))) 1 :=
      ⟨⟨1, padding_step bit value rest⟩, le_rfl⟩
    obtain ⟨tail⟩ := ih (value && !bit)
    have run := EvalsToInTime.trans machine.step 1 (rest.length + 1) _ _ _ first tail
    exact ⟨by simpa only [List.all_cons, List.length_cons, Bool.and_assoc] using run⟩

private theorem tail_test {n width : Nat} (h : n ≤ width) (witness : Fin width → Bool) :
    ((witnessTail h witness).all (! ·)) = decide (∀ i : Fin width, n ≤ i.val → witness i = false) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro hz i hi
    let tail : Fin (width - n) := ⟨i.val - n, by have isLt := i.isLt; omega⟩
    have he : (tail.natAdd n).cast (Nat.add_sub_of_le h) = i := by
      apply Fin.ext
      simp [tail]
      omega
    have hmem : witness i ∈ witnessTail h witness := by
      unfold witnessTail
      rw [List.mem_ofFn]
      exact ⟨tail, congrArg witness he⟩
    simpa using hz _ hmem
  · intro hz b hb
    rw [witnessTail, List.mem_ofFn] at hb
    obtain ⟨i, rfl⟩ := hb
    have hb := hz ((i.natAdd n).cast (Nat.add_sub_of_le h)) (by simp [Fin.val_natAdd])
    simp [hb]

theorem run_prepared {n width : Nat} (C : BooleanCircuit n) (h : n ≤ width) (witness : Fin width → Bool) :
    let input := preparedInput C h witness
    Nonempty (TM2OutputsInTime machine input (some [circuitWitnessAtWidth h C witness])
      (32 * (input.length + 1) ^ 2 + (width - n) + 1)) := by
  let x : Transcript n := fun i => witness (i.castLE h)
  let padding := witnessTail h witness
  let input := preparedInput C h witness
  let clock := 32 * (input.length + 1) ^ 2
  have detect := ActualRankEncoding.readCircuit_encode C padding
  have base := (RawCircuitTM.decode_and_evaluate_quadratic detect x).1
  have linked := embed_run evaluation (fun _ _ he => he) (fun _ => rfl) (fun _ => [])
    RawCircuitTM.instructions instructions (fun _ => rfl) base
  rw [initial, image_eq] at linked
  obtain ⟨run⟩ := linked
  obtain ⟨tail⟩ := padding_run padding (C.eval x)
  have hcombine := EvalsToInTime.trans machine.step clock (padding.length + 1)
    (initList machine input) (pending padding (C.eval x)) _ run tail
  change EvalsToInTime machine.step _ (some (haltList machine [_])) (_ + _) at hcombine
  rw [tail_test] at hcombine
  change Nonempty (EvalsToInTime machine.step (initList machine input)
    (some (haltList machine [circuitWitnessAtWidth h C witness])) (clock + (width - n) + 1))
  exact ⟨by simpa only [padding, witnessTail, List.length_ofFn, circuitWitnessAtWidth, x,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcombine⟩

/-- For a canonical word the prepared verifier's actual computation
returns the fixed-width accepting-witness predicate within a quadratic
clock in the original word length. -/
theorem run_raw_parity_witness_prepared {word : List Bool} {q : CircuitQuery}
    (hq : readParityCircuit word = some q) (witness : Fin word.length → Bool) :
    ∃ h : q.1 ≤ word.length,
      (preparedInput q.2 h witness).length = 2 * word.length ∧
      Nonempty (TM2OutputsInTime machine (preparedInput q.2 h witness)
        (some [rawParityWitness word witness]) (timeBound word.length)) := by
  have h := (read_arity_nodes_le hq).1
  have hword := congrArg List.length (encode_parity_circuit_of_read hq)
  simp only [encodeParityCircuit, List.length_append, ThresholdEncoding.unary_length] at hword
  have hlen : (preparedInput q.2 h witness).length = 2 * word.length := by
    simp only [preparedInput, RawCircuitTM.input, List.length_append, List.length_ofFn, witnessTail,
      ThresholdEncoding.unary_length]
    omega
  refine ⟨h, hlen, ?_⟩
  obtain ⟨run⟩ := run_prepared q.2 h witness
  have hw : rawParityWitness word witness = circuitWitnessAtWidth h q.2 witness := by
    simp only [rawParityWitness, hq, dite_eq_left h]
  rw [hw]
  refine ⟨⟨run.toEvalsTo, run.steps_le_m.trans ?_⟩⟩
  rw [timeBound, hlen]
  omega

end NPOracle.RawParityWitnessTM
