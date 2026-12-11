import Theoretical.Machines.Circuits.CircuitEvalTMModel
import Theoretical.Machines.Circuits.CircuitWork
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

namespace NPOracle.CircuitEvalTM

open Turing StateTransition

private abbrev RunsIn (start final : Cfg) (bound : Nat) : Prop :=
  Nonempty (EvalsToInTime machine.step start (some final) bound)

private theorem one {a b : Cfg} (h : machine.step a = some b) : RunsIn a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {a b c : Cfg} {p q : Nat} (h : RunsIn a b p) (k : RunsIn b c q) :
    RunsIn a c (p + q) := by
  obtain ⟨h⟩ := h
  obtain ⟨k⟩ := k
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans machine.step p q a b (some c) h k⟩

private theorem widen {a b : Cfg} {p q : Nat} (h : RunsIn a b p) (hp : p ≤ q) : RunsIn a b q := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo, h.steps_le_m.trans hp⟩⟩

private def lookingUp (program : List Token) (wires results displaced : List Bool) : Cfg :=
  config (some .lookup) clear program wires results displaced

private def restoring (bit : Bool) (program : List Token) (wires results displaced : List Bool) : Cfg :=
  config (some .restore) { clear with saved := bit } program wires results displaced

private theorem literal_step (bit : Bool) (program : List Token) (wires results : List Bool) :
    machine.step (ready ((if bit then Token.one else Token.zero) :: program) wires results) =
      some (ready program wires (bit :: results)) := by
  cases bit <;>
    simp [machine, ready, config, instructions, onToken, pushLiteral, jump, clear, FinTM2.step, TM2.step, TM2.stepAux, List.head?_cons, List.tail_cons] <;>
    congr <;> funext k <;> cases k <;> rfl

private theorem neg_step (bit : Bool) (program : List Token) (wires results : List Bool) :
    machine.step (ready (.neg :: program) wires (bit :: results)) =
      some (ready program wires ((!bit) :: results)) := by
  simp [machine, ready, config, instructions, onToken, unaryCode, jump, clear, FinTM2.step, TM2.step, TM2.stepAux, List.head?_cons, List.tail_cons]
  congr
  funext k
  cases k <;> rfl

private theorem conj_step (a b : Bool) (program : List Token) (wires results : List Bool) :
    machine.step (ready (.conj :: program) wires (b :: a :: results)) =
      some (ready program wires ((a && b) :: results)) := by
  simp [machine, ready, config, instructions, onToken, binaryCode, jump, clear, FinTM2.step, TM2.step, TM2.stepAux, List.head?_cons, List.tail_cons]
  congr
  funext k
  cases k <;> rfl

private theorem disj_step (a b : Bool) (program : List Token) (wires results : List Bool) :
    machine.step (ready (.disj :: program) wires (b :: a :: results)) =
      some (ready program wires ((a || b) :: results)) := by
  simp [machine, ready, config, instructions, onToken, binaryCode, jump, clear, FinTM2.step, TM2.step, TM2.stepAux, List.head?_cons, List.tail_cons]
  congr
  funext k
  cases k <;> rfl

private theorem xor_step (a b : Bool) (program : List Token) (wires results : List Bool) :
    machine.step (ready (.xor :: program) wires (b :: a :: results)) =
      some (ready program wires (Bool.xor a b :: results)) := by
  simp [machine, ready, config, instructions, onToken, binaryCode, jump, clear, FinTM2.step, TM2.step, TM2.stepAux, List.head?_cons, List.tail_cons]
  congr
  funext k
  cases k <;> rfl

private theorem save_step (bit : Bool) (program : List Token) (wires results : List Bool) :
    machine.step (ready (.save :: program) wires (bit :: results)) =
      some (ready program (bit :: wires) results) := by
  simp [machine, ready, config, instructions, onToken, saveCode, jump, clear, FinTM2.step, TM2.step, TM2.stepAux, List.head?_cons, List.tail_cons]
  congr
  funext k
  cases k <;> rfl

private theorem drop_wire_step (bit : Bool) (program : List Token) (wires results : List Bool) :
    machine.step (ready (.dropWire :: program) (bit :: wires) results) =
      some (ready program wires results) := by
  simp [machine, ready, config, instructions, onToken, jump, clear, FinTM2.step, TM2.step, TM2.stepAux,
    List.head?_cons, List.tail_cons]
  congr
  funext k
  cases k <;> rfl

private theorem halt_step (wires results : List Bool) :
    machine.step (ready [] wires results) = some (config none clear [] wires results []) := by
  simp [machine, ready, config, instructions, onToken, jump, clear, FinTM2.step, TM2.step, TM2.stepAux, List.head?_nil, List.tail_nil]
  congr
  funext k
  cases k <;> rfl

private theorem begin_read_step (program : List Token) (wires results : List Bool) :
    machine.step (ready (.read :: program) wires results) =
      some (lookingUp program wires results []) := by
  simp [machine, ready, lookingUp, config, instructions, onToken, jump, clear, FinTM2.step, TM2.step, TM2.stepAux, List.head?_cons, List.tail_cons]
  congr
  funext k
  cases k <;> rfl

private theorem displace_step (bit : Bool) (program : List Token) (wires results displaced : List Bool) :
    machine.step (lookingUp (.skip :: program) (bit :: wires) results displaced) =
      some (lookingUp program wires results (bit :: displaced)) := by
  simp [machine, lookingUp, config, instructions, onToken, jump, clear, FinTM2.step, TM2.step, TM2.stepAux, List.head?_cons, List.tail_cons]
  congr
  funext k
  cases k <;> rfl

private theorem select_step (bit : Bool) (program : List Token) (wires results displaced : List Bool) :
    machine.step (lookingUp (.endIndex :: program) (bit :: wires) results displaced) =
      some (restoring bit program (bit :: wires) results displaced) := by
  simp [machine, lookingUp, restoring, config, instructions, onToken, clear, FinTM2.step, TM2.step, TM2.stepAux, List.head?_cons, List.tail_cons]
  congr
  funext k
  cases k <;> rfl

private theorem restore_step (selected bit : Bool) (program : List Token) (wires results displaced : List Bool) :
    machine.step (restoring selected program wires results (bit :: displaced)) =
      some (restoring selected program (bit :: wires) results displaced) := by
  simp [machine, restoring, config, instructions, clear, FinTM2.step, TM2.step, TM2.stepAux, List.head?_cons, List.tail_cons]
  congr
  funext k
  cases k <;> rfl

private theorem finish_read_step (selected : Bool) (program : List Token) (wires results : List Bool) :
    machine.step (restoring selected program wires results []) =
      some (ready program wires (selected :: results)) := by
  simp [machine, restoring, ready, config, instructions, jump, clear, FinTM2.step, TM2.step, TM2.stepAux, List.head?_nil, List.tail_nil]
  congr
  funext k
  cases k <;> rfl

private theorem restore_run (selected : Bool) (program : List Token) (wires results displaced : List Bool) :
    RunsIn (restoring selected program wires results displaced)
      (ready program (displaced.reverse ++ wires) (selected :: results)) (displaced.length + 1) := by
  induction displaced generalizing wires with
  | nil => exact one (finish_read_step selected program wires results)
  | cons bit rest ih =>
    have h := thenRun (one (restore_step selected bit program wires results rest)) (ih (bit :: wires))
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (rest.length + 1)] using h

private theorem lookup_run (program : List Token) (wires results displaced : List Bool) (index : Nat)
    (hi : index < wires.length) :
    RunsIn (lookingUp (List.replicate index Token.skip ++ Token.endIndex :: program) wires results displaced)
      (ready program (displaced.reverse ++ wires) (wires[index] :: results))
      (2 * index + displaced.length + 2) := by
  induction index generalizing wires displaced with
  | zero =>
    cases wires with
    | nil => simp at hi
    | cons bit rest =>
      have h := thenRun (one (select_step bit program rest results displaced))
        (restore_run bit program (bit :: rest) results displaced)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  | succ i ih =>
    cases wires with
    | nil => simp at hi
    | cons bit rest =>
      have hi' : i < rest.length := by simpa only [List.length_cons, Nat.add_lt_add_iff_right] using hi
      have h := thenRun (one (displace_step bit (List.replicate i Token.skip ++ Token.endIndex :: program)
        rest results displaced)) (ih rest (bit :: displaced) hi')
      have htime : 1 + (2 * i + (bit :: displaced).length + 2) =
          2 * (i + 1) + displaced.length + 2 := by simp only [List.length_cons]; omega
      rw [htime] at h
      simpa only [List.replicate_succ, List.cons_append, List.reverse_cons, List.append_assoc,
        List.singleton_append, List.nil_append, List.getElem_cons_succ] using h

private theorem execute_read (program : List Token) (wires results : List Bool) (index : Nat)
    (hi : index < wires.length) :
    RunsIn (ready (readCode index ++ program) wires results)
      (ready program wires (wires[index] :: results)) (2 * index + 3) := by
  have h := thenRun (one (begin_read_step
    (List.replicate index Token.skip ++ Token.endIndex :: program) wires results))
    (lookup_run program wires results [] index hi)
  simpa only [readCode, List.cons_append, List.append_assoc, List.singleton_append,
    List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero,
    show 1 + (2 * index + 2) = 2 * index + 3 by omega] using h

private theorem wire_index_lt {n : Nat} (x : Transcript n) (i : Fin n) :
    n - 1 - i.val < (wireStore x).length := by
  have h := i.isLt
  simp only [wireStore, List.length_reverse, List.length_ofFn]
  omega

private theorem read_wire {n : Nat} (x : Transcript n) (i : Fin n) :
    (wireStore x)[n - 1 - i.val]'(wire_index_lt x i) = x i := by
  unfold wireStore
  rw [List.getElem_reverse, List.getElem_ofFn]
  congr 1
  apply Fin.ext
  simp only [List.length_ofFn]
  have hi := i.isLt
  omega

private theorem wireStore_snoc {n : Nat} (x : Transcript n) (b : Bool) :
    wireStore (Fin.snoc x b) = b :: wireStore x := by
  unfold wireStore
  rw [Fin.snoc_eq_append, List.ofFn_fin_append, List.reverse_append]
  rfl

private theorem execute_formula {n : Nat} (p : BoolFormula (Fin n)) (x : Transcript n)
    (program : List Token) (results : List Bool) :
    RunsIn (ready (formulaCode p ++ program) (wireStore x) results)
      (ready program (wireStore x) (p.eval x :: results)) ((2 * n + 3) * p.size) := by
  induction p generalizing program results with
  | literal b =>
    exact widen (one (literal_step b program (wireStore x) results)) (by simp [BoolFormula.size])
  | input i =>
    have h := execute_read program (wireStore x) results (n - 1 - i.val) (wire_index_lt x i)
    rw [read_wire] at h
    exact widen h (by simp only [BoolFormula.size, Nat.mul_one]; omega)
  | neg p ih =>
    have h := thenRun (ih (.neg :: program) results) (one (neg_step (p.eval x) program (wireStore x) results))
    apply widen (p := (2 * n + 3) * p.size + 1)
    · simpa only [formulaCode, BoolFormula.eval, List.append_assoc, List.singleton_append] using h
    · rw [BoolFormula.size, Nat.mul_add, Nat.mul_one]
      omega
  | conj p q hp hq =>
    have h := thenRun (thenRun (hp (formulaCode q ++ .conj :: program) results)
      (hq (.conj :: program) (p.eval x :: results)))
      (one (conj_step (p.eval x) (q.eval x) program (wireStore x) results))
    apply widen (p := (2 * n + 3) * p.size + (2 * n + 3) * q.size + 1)
    · simpa only [formulaCode, BoolFormula.eval, List.append_assoc, List.singleton_append] using h
    · simp only [BoolFormula.size, Nat.mul_add, Nat.mul_one]
      omega
  | disj p q hp hq =>
    have h := thenRun (thenRun (hp (formulaCode q ++ .disj :: program) results)
      (hq (.disj :: program) (p.eval x :: results)))
      (one (disj_step (p.eval x) (q.eval x) program (wireStore x) results))
    apply widen (p := (2 * n + 3) * p.size + (2 * n + 3) * q.size + 1)
    · simpa only [formulaCode, BoolFormula.eval, List.append_assoc, List.singleton_append] using h
    · simp only [BoolFormula.size, Nat.mul_add, Nat.mul_one]
      omega
  | xor p q hp hq =>
    have h := thenRun (thenRun (hp (formulaCode q ++ .xor :: program) results)
      (hq (.xor :: program) (p.eval x :: results)))
      (one (xor_step (p.eval x) (q.eval x) program (wireStore x) results))
    apply widen (p := (2 * n + 3) * p.size + (2 * n + 3) * q.size + 1)
    · simpa only [formulaCode, BoolFormula.eval, List.append_assoc, List.singleton_append] using h
    · simp only [BoolFormula.size, Nat.mul_add, Nat.mul_one]
      omega

private def nodesBefore {n : Nat} (C : BooleanCircuit n) (k : Nat) (h : k ≤ C.gateCount) : Nat :=
  ((List.finRange k).map fun i => (C.gate (i.castLE h)).size).sum

private theorem nodesBefore_succ {n : Nat} (C : BooleanCircuit n) (k : Nat) (h : k + 1 ≤ C.gateCount) :
    nodesBefore C (k + 1) h =
      nodesBefore C k (Nat.le_of_succ_le h) + (C.gate ⟨k, h⟩).size := by
  simp only [nodesBefore, List.finRange_succ_last, List.map_append, List.sum_append,
    List.map_map, List.map_singleton, List.sum_singleton]
  rfl

private theorem execute_gates {n : Nat} (C : BooleanCircuit n) (x : Transcript n)
    (k : Nat) (h : k ≤ C.gateCount) (program : List Token) (results : List Bool) :
    RunsIn (ready (gatesCode C k h ++ program) (wireStore x) results)
      (ready program (wireStore (C.values x k h)) results)
      ((2 * (n + C.gateCount) + 3) * (3 * nodesBefore C k h) + k) := by
  induction k generalizing program with
  | zero =>
    simp only [gatesCode, nodesBefore, List.finRange_zero, List.map_nil, List.sum_nil,
      Nat.mul_zero, Nat.add_zero, List.nil_append]
    exact ⟨EvalsToInTime.refl machine.step _⟩
  | succ k ih =>
    let earlier := C.values x k (Nat.le_of_succ_le h)
    let gate := C.gate ⟨k, h⟩
    have hf := execute_formula gate.lower earlier (.save :: program) results
    have hg := thenRun hf (one (save_step (gate.eval earlier) program (wireStore earlier) results))
    have hstep := thenRun (ih (Nat.le_of_succ_le h) (formulaCode gate.lower ++ .save :: program)) hg
    have hwidth : 2 * (n + k) + 3 ≤ 2 * (n + C.gateCount) + 3 := by omega
    have hcost : (2 * (n + k) + 3) * gate.lower.size ≤
        (2 * (n + C.gateCount) + 3) * (3 * gate.size) :=
      Nat.mul_le_mul hwidth ((Nat.le_succ _).trans (UnboundedFormula.lower_size gate))
    have htime :
        (2 * (n + C.gateCount) + 3) * (3 * nodesBefore C k (Nat.le_of_succ_le h)) + k +
            ((2 * (n + k) + 3) * gate.lower.size + 1) ≤
          (2 * (n + C.gateCount) + 3) * (3 * nodesBefore C (k + 1) h) + (k + 1) := by
      rw [nodesBefore_succ, Nat.mul_add 3, Nat.mul_add (2 * (n + C.gateCount) + 3)]
      dsimp only [gate] at hcost ⊢
      omega
    simpa only [gatesCode, BooleanCircuit.values, wireStore_snoc, List.append_assoc,
      List.singleton_append] using widen hstep htime

private theorem execute_circuit {n : Nat} (C : BooleanCircuit n) (x : Transcript n)
    (program : List Token) (results : List Bool) :
    RunsIn (ready (circuitCode C ++ program) (wireStore x) results)
      (ready program (wireStore (C.values x C.gateCount le_rfl)) (C.eval x :: results))
      ((2 * (n + C.gateCount) + 3) * (3 * C.formulaNodes) + C.gateCount +
        (2 * (n + C.gateCount) + 3)) := by
  let v := C.values x C.gateCount le_rfl
  let i := n + C.gateCount - 1 - C.output.val
  have hgate := execute_gates C x C.gateCount le_rfl (readCode i ++ program) results
  have hread := execute_read program (wireStore v) results i (wire_index_lt v C.output)
  rw [read_wire] at hread
  have hn : nodesBefore C C.gateCount le_rfl = C.formulaNodes := rfl
  have htime : (2 * (n + C.gateCount) + 3) * (3 * nodesBefore C C.gateCount le_rfl) +
        C.gateCount + (2 * i + 3) ≤
      (2 * (n + C.gateCount) + 3) * (3 * C.formulaNodes) + C.gateCount +
        (2 * (n + C.gateCount) + 3) := by
    rw [hn]
    dsimp [i]
    omega
  simpa only [circuitCode, List.append_assoc, i, v, BooleanCircuit.eval] using widen (thenRun hgate hread) htime

/-- Execute the circuit on a preloaded wire stack and preserve the gate values. -/
theorem run_circuit {n : Nat} (C : BooleanCircuit n) (x : Transcript n) :
    Nonempty (EvalsToInTime machine.step (circuitStart C x) (some (circuitFinal C x))
      (circuitTime C)) ∧ machine.step (circuitFinal C x) = none := by
  have h := thenRun (execute_circuit C x [] []) (one (halt_step _ _))
  exact ⟨by simpa only [circuitStart, circuitFinal, circuitTime, List.append_nil, Nat.add_assoc] using h, rfl⟩

private theorem execute_inputs (bits wires results : List Bool) (program : List Token) :
    RunsIn (ready (inputCode bits ++ program) wires results)
      (ready program (bits.reverse ++ wires) results) (2 * bits.length) := by
  induction bits generalizing wires with
  | nil => exact ⟨EvalsToInTime.refl machine.step _⟩
  | cons b bits ih =>
    have h := thenRun (thenRun (one (literal_step b (.save :: (inputCode bits ++ program)) wires results))
      (one (save_step b (inputCode bits ++ program) wires results))) (ih (b :: wires))
    simpa only [inputCode, List.cons_append, List.reverse_cons, List.append_assoc, List.singleton_append, List.nil_append,
      List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_comm 2 (2 * bits.length)] using h

private theorem execute_cleanup (program : List Token) (wires results : List Bool) :
    RunsIn (ready (List.replicate wires.length .dropWire ++ program) wires results)
      (ready program [] results) wires.length := by
  induction wires with
  | nil => exact ⟨EvalsToInTime.refl machine.step _⟩
  | cons bit wires ih =>
    have h := thenRun (one (drop_wire_step bit (List.replicate wires.length .dropWire ++ program) wires results)) ih
    simpa only [List.length_cons, List.replicate_succ, List.cons_append, Nat.add_comm 1 wires.length] using h

/-- Call the evaluator on one circuit and resume the supplied program,
leaving the previous results below the new output. -/
theorem execute_encoded_circuit {n : Nat} (C : BooleanCircuit n) (x : Transcript n)
    (program : List Token) (results : List Bool) :
    Nonempty (EvalsToInTime machine.step (ready (encodedCircuit C x ++ program) [] results)
      (some (ready program [] (C.eval x :: results))) (2 * n + (circuitTime C - 1) + (n + C.gateCount))) := by
  let v := C.values x C.gateCount le_rfl
  let tail := List.replicate (n + C.gateCount) Token.dropWire
  have hv : (wireStore v).length = n + C.gateCount := by simp
  have hload := execute_inputs (List.ofFn x) [] results (circuitCode C ++ (tail ++ program))
  simp only [List.append_nil, List.length_ofFn] at hload
  have hcleanup := execute_cleanup program (wireStore v) (C.eval x :: results)
  rw [hv] at hcleanup
  have exec := thenRun (thenRun hload (execute_circuit C x (tail ++ program) results)) hcleanup
  have ht : circuitTime C - 1 =
      (2 * (n + C.gateCount) + 3) * (3 * C.formulaNodes) + C.gateCount + (2 * (n + C.gateCount) + 3) := by
    unfold circuitTime
    omega
  simpa only [encodedCircuit, List.append_assoc, ht, tail] using exec

private theorem execute_invocations (jobs : List Invocation) (results : List Bool) :
    RunsIn (ready (jobs.flatMap Invocation.code) [] results)
      (ready [] [] ((jobs.map Invocation.value).reverse ++ results)) (jobs.map Invocation.time).sum := by
  induction jobs generalizing results with
  | nil => exact ⟨EvalsToInTime.refl machine.step _⟩
  | cons job jobs ih =>
    have hjob := execute_encoded_circuit job.circuit job.input (jobs.flatMap Invocation.code) results
    have h := thenRun hjob (ih (job.value :: results))
    simpa only [Invocation.code, Invocation.value, Invocation.time, List.flatMap_cons, List.map_cons,
      List.reverse_cons, List.append_assoc, List.singleton_append, List.sum_cons] using h

/-- The same machine evaluates a concatenated job list in the sum of its
individual bounds, plus one final halt step. -/
theorem circuit_machine_batch (jobs : List Invocation) :
    Nonempty (TM2OutputsInTime machine (jobs.flatMap Invocation.code)
      (some (jobs.map Invocation.value).reverse) ((jobs.map Invocation.time).sum + 1)) := by
  let program := jobs.flatMap Invocation.code
  let values := (jobs.map Invocation.value).reverse
  have hstart : initList machine program = ready program [] [] := by
    unfold initList ready config
    congr
    funext k
    cases k <;> rfl
  have hfinal : haltList machine values = config none clear [] [] values [] := by
    unfold haltList config
    congr
    funext k
    cases k <;> rfl
  have h := execute_invocations jobs []
  simp only [List.append_nil] at h
  change Nonempty (EvalsToInTime _ (initList machine program) (some (haltList machine values)) _)
  rw [hstart, hfinal]
  exact thenRun h (one (halt_step [] values))

/-- One finite machine evaluates every encoded circuit and returns its
single output bit in the standard TM2 output configuration. -/
theorem circuit_machine_outputs {n : Nat} (C : BooleanCircuit n) (x : Transcript n) :
    Nonempty (TM2OutputsInTime machine (encodedCircuit C x) (some [C.eval x])
      (2 * n + circuitTime C + (n + C.gateCount))) := by
  have ht : 2 * n + (circuitTime C - 1) + (n + C.gateCount) + 1 =
      2 * n + circuitTime C + (n + C.gateCount) := by
    unfold circuitTime
    omega
  let job : Invocation := ⟨n, C, x⟩
  let returns (code : List Token) :=
    Nonempty (TM2OutputsInTime machine code (some ([job].map Invocation.value).reverse)
      (([job].map Invocation.time).sum + 1))
  have h : returns (encodedCircuit C x) :=
    congrArg returns (List.flatMap_singleton Invocation.code job) ▸ circuit_machine_batch [job]
  simpa only [List.map_cons, List.map_nil, List.reverse_singleton, List.sum_cons, List.sum_nil,
    Nat.add_zero, returns, Invocation.value, Invocation.time, job, ht] using! h

private theorem formula_code_length {n : Nat} (p : BoolFormula (Fin n)) :
    (formulaCode p).length ≤ (n + 2) * p.size := by
  induction p with
  | literal b => simp [formulaCode, BoolFormula.size]
  | input i =>
    simp only [formulaCode, readCode, List.length_cons, List.length_append, List.length_replicate,
      List.length_nil, BoolFormula.size, Nat.mul_one]
    omega
  | neg p ih =>
    simp only [formulaCode, List.length_append, List.length_singleton, BoolFormula.size, Nat.mul_add, Nat.mul_one]
    omega
  | conj p q hp hq | disj p q hp hq | xor p q hp hq =>
    simp only [formulaCode, List.length_append, List.length_singleton, BoolFormula.size, Nat.mul_add, Nat.mul_one]
    omega

private theorem gates_code_length {n : Nat} (C : BooleanCircuit n) (k : Nat) (h : k ≤ C.gateCount) :
    (gatesCode C k h).length ≤ (n + C.gateCount + 2) * (3 * nodesBefore C k h) + k := by
  induction k with
  | zero => simp [gatesCode]
  | succ k ih =>
    let p := C.gate ⟨k, h⟩
    have hwidth : n + k + 2 ≤ n + C.gateCount + 2 := by omega
    have hf := (formula_code_length p.lower).trans
      (Nat.mul_le_mul hwidth ((Nat.le_succ _).trans (UnboundedFormula.lower_size p)))
    rw [gatesCode, List.length_append, List.length_append, List.length_singleton, nodesBefore_succ,
      Nat.mul_add 3, Nat.mul_add (n + C.gateCount + 2)]
    have hk := ih (Nat.le_of_succ_le h)
    dsimp only [p] at hf
    omega

private theorem input_code_length (bits : List Bool) : (inputCode bits).length = 2 * bits.length := by
  induction bits with
  | nil => rfl
  | cons b tail ih => simp [inputCode, ih, Nat.mul_succ, Nat.add_assoc]

theorem encoded_circuit_length {n : Nat} (C : BooleanCircuit n) (x : Transcript n) :
    (encodedCircuit C x).length ≤ 2 * n + (n + C.gateCount + 2) * (3 * C.formulaNodes + 1) +
      C.gateCount + (n + C.gateCount) := by
  have h := gates_code_length C C.gateCount le_rfl
  change (gatesCode C C.gateCount le_rfl).length ≤ (n + C.gateCount + 2) * (3 * C.formulaNodes) +
    C.gateCount at h
  simp only [encodedCircuit, circuitCode, readCode, List.length_append, input_code_length,
    List.length_ofFn, List.length_cons, List.length_replicate, List.length_nil, Nat.mul_add, Nat.mul_one]
  omega

private theorem size_le_formula_code_length {n : Nat} (p : BoolFormula (Fin n)) :
    p.size ≤ (formulaCode p).length := by
  induction p with
  | literal b => simp [formulaCode, BoolFormula.size]
  | input i => simp [formulaCode, readCode, BoolFormula.size]
  | neg p ih =>
    simp only [formulaCode, List.length_append, List.length_singleton, BoolFormula.size]
    omega
  | conj p q hp hq | disj p q hp hq | xor p q hp hq =>
    simp only [formulaCode, List.length_append, List.length_singleton, BoolFormula.size]
    omega

private theorem main_code_length_lower {n : Nat} (C : BooleanCircuit n) (k : Nat) (h : k ≤ C.gateCount) :
    nodesBefore C k h + k ≤ (gatesCode C k h).length := by
  induction k with
  | zero => simp [gatesCode, nodesBefore]
  | succ k ih =>
    have hg := (UnboundedFormula.size_le_lower_size (C.gate ⟨k, h⟩)).trans
      (size_le_formula_code_length (C.gate ⟨k, h⟩).lower)
    have hs := ih (Nat.le_of_succ_le h)
    simp only [gatesCode, nodesBefore_succ, List.length_append, List.length_singleton]
    omega

theorem circuitCode_size_le {n : Nat} (C : BooleanCircuit n) :
    C.formulaNodes + C.gateCount ≤ (circuitCode C).length := by
  have h := main_code_length_lower C C.gateCount le_rfl
  change C.formulaNodes + C.gateCount ≤ (gatesCode C C.gateCount le_rfl).length at h
  exact h.trans (by simp [circuitCode])

/-- On the encoded input word the actual running time is quadratic in its
token length, including input loading and cleanup. -/
theorem circuit_machine_quadratic {n : Nat} (C : BooleanCircuit n) (x : Transcript n) :
    Nonempty (TM2OutputsInTime machine (encodedCircuit C x) (some [C.eval x])
      (16 * ((encodedCircuit C x).length + 1) ^ 2)) := by
  let L := (encodedCircuit C x).length
  have hmain := main_code_length_lower C C.gateCount le_rfl
  change C.formulaNodes + C.gateCount ≤ (gatesCode C C.gateCount le_rfl).length at hmain
  have hlen : L = 2 * n + ((gatesCode C C.gateCount le_rfl).length +
        (readCode (n + C.gateCount - 1 - C.output.val)).length) + (n + C.gateCount) := by
    simp only [L, encodedCircuit, circuitCode, List.length_append, input_code_length,
      List.length_ofFn, List.length_replicate]
  have hw : n + C.gateCount ≤ L := by omega
  have hn : n ≤ L := by omega
  have hg : C.gateCount ≤ L := by omega
  have hs : C.formulaNodes ≤ L := by omega
  have hprod :
      (2 * (n + C.gateCount) + 3) * (3 * C.formulaNodes) ≤ (2 * L + 3) * (3 * L) :=
    Nat.mul_le_mul (by omega) (by omega)
  have htime : 2 * n + circuitTime C + (n + C.gateCount) ≤ 16 * (L + 1) ^ 2 := by
    unfold circuitTime
    nlinarith only [hprod, hn, hg, hw, Nat.zero_le L, Nat.zero_le (L ^ 2)]
  obtain ⟨hr⟩ := circuit_machine_outputs C x
  exact ⟨⟨hr.toEvalsTo, hr.steps_le_m.trans htime⟩⟩

end NPOracle.CircuitEvalTM
