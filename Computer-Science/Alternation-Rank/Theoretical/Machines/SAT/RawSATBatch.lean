import Theoretical.Machines.SAT.RawSATBatchModel
import Theoretical.Machines.SAT.SATWitnessMalformed
import Theoretical.Machines.SAT.SATQueryCertificate
import Theoretical.Hierarchy.Field.ResidueInterpolationTM
import Theoretical.Hierarchy.Advice.BatchSATCertificate
import Theoretical.Hierarchy.Advice.QueryTapeDispatch

namespace NPOracle.RawSATBatch

open Turing StateTransition SATQueryCertificate BatchAdvice

private theorem read_width {word : List Bool} {q : Query} (h : read word = some q) : q.width ≤ word.length := by
  rw [read_exact h, encode, List.length_append, ThresholdEncoding.unary_length]
  omega

private theorem padded_circuit_eval {width : Nat} {word : List Bool} {q : Query}
    (h : read word = some q) (wide : q.width ≤ width) (assignment : Transcript width) :
    (paddedCircuit width word).eval assignment = q.formula.eval (fun i => assignment (i.castLE wide)) := by
  simp only [paddedCircuit, h, dite_eq_left wide, BooleanCircuit.eval_ofFormula, UnboundedFormula.rename_inputs_eval]

private theorem padded_witness {width : Nat} {word : List Bool} {q : Query}
    (h : read word = some q) (wide : q.width ≤ width) (input : Transcript width) :
    (witnessWord word input).length = q.width ∧
      assignment q (witnessWord word input) = fun i => input (i.castLE wide) := by
  have hl : (witnessWord word input).length = q.width := by
    simp [witnessWord, h, Nat.min_eq_left wide]
  refine ⟨hl, ?_⟩
  funext i
  change (witnessWord word input)[i.val]?.getD false = _
  have hi : i.val < (witnessWord word input).length := by rw [hl]; exact i.isLt
  rw [List.getElem?_eq_getElem hi]
  simp [witnessWord, h]
  exact congrArg input (Fin.ext rfl)

/-- The typed circuit adapter preserves the raw SAT yes/no result under
the width bound; invalid query codes remain unsatisfiable. -/
theorem padded_circuit_sat_bit (width : Nat) (word : List Bool) (hsize : word.length ≤ width) :
    circuitSATBit (paddedCircuit width word) = answerBit word := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [circuit_sat_bit_true, answerBit, decide_eq_true_eq, sat_iff_read]
  constructor
  · rintro ⟨a, ha⟩
    cases hr : read word with
    | none => simp [paddedCircuit, hr] at ha
    | some q =>
      have hq := (read_width hr).trans hsize
      exact ⟨q, rfl, fun i => a (i.castLE hq), (padded_circuit_eval hr hq a).symm ▸ ha⟩
  · rintro ⟨q, hr, a, ha⟩
    have hq := (read_width hr).trans hsize
    let extended (i : Fin width) : Bool := if hi : i.val < q.width then a ⟨i.val, hi⟩ else false
    refine ⟨extended, ?_⟩
    have he : (fun i : Fin q.width => extended (i.castLE hq)) = a := by
      funext i
      simp [extended, i.isLt]
    rw [padded_circuit_eval hr hq, he, ha]

/-- The selected typed SAT assignment is a certificate for the original
raw word using the verified two-stack SAT witness machine. -/
theorem typed_yes_runs_raw_verifier {width : Nat} (word : List Bool) (hsize : word.length ≤ width)
    (a : Transcript width) (hyes : (paddedCircuit width word).eval a = true) :
    ∃ finish : SATWitnessVerificationTM.Cfg,
      Nonempty (EvalsToInTime SATWitnessVerificationTM.machine.step
        (SATWitnessVerificationTM.start word (witnessWord word a)) (some finish)
        (SATWitnessVerificationTM.timeBound word.length)) ∧
      finish.l = none ∧ finish.stk (.evaluate .results) = [true] := by
  cases hr : read word with
  | none => simp [paddedCircuit, hr] at hyes
  | some q =>
    have wide := (read_width hr).trans hsize
    rw [padded_circuit_eval hr wide] at hyes
    obtain ⟨len, input⟩ := padded_witness hr wide a
    simpa only [input, hyes] using SATWitnessVerificationTM.run_witness_value hr (witnessWord word a) len

/-- The executable batch's response agrees with the typed simulation
that supplies genuine SAT bits to each preassigned occurrence. -/
theorem typed_batch_output {Tape : Type} {slots : Nat} (sim : RawSimulator Tape slots) (width : Nat)
    (word : List Bool) (tape : Tape) (hsize : ∀ i, (sim.query word tape i).length ≤ width) :
    (sim.typed width).output word tape (fun i => circuitSATBit ((sim.typed width).query word tape i)) =
      sim.output word tape (fun i => answerBit (sim.query word tape i)) := by
  apply congrArg (sim.output word tape)
  funext i
  exact padded_circuit_sat_bit width _ (hsize i)

private abbrev RunsIn (oracle : List Bool → Bool) (a b : Transport) (n : Nat) :=
  Nonempty (EvalsToInTime (step oracle) a (some b) n)

private theorem one {oracle : List Bool → Bool} {a b : Transport} (h : step oracle a = some b) : RunsIn oracle a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {oracle : List Bool → Bool} {a b c : Transport} {p q : Nat}
    (h : RunsIn oracle a b p) (k : RunsIn oracle b c q) : RunsIn oracle a c (p + q) := by
  obtain ⟨st⟩ := h
  obtain ⟨en⟩ := k
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (step oracle) p q _ _ _ st en⟩

private theorem sending_lift (oracle : List Bool → Bool) (pending : List (List Bool)) (reversed : List Bool)
    (word : List Bool) : RunsIn oracle (.sending pending reversed (QueryTapeDispatch.start word))
      (.sending pending reversed (.answered (oracle word))) (2 * (word.length + 1) + 1) := by
  refine map_timed_run (Transport.sending pending reversed) (fun a b h => ?_) (QueryTapeDispatch.dispatch_word_clock oracle word)
  cases a with
  | answered _ => cases h
  | copying _ => exact congrArg (Option.map (Transport.sending pending reversed)) h

/-- The entire raw query list is present before the first oracle answer.
Each word is copied by actual finite TM₂ transport steps, then the
corresponding bit is recorded in original occurrence order. -/
theorem run_batch_transport (oracle : List Bool → Bool) (words : List (List Bool)) (reversed : List Bool) :
    Nonempty (EvalsToInTime (step oracle) (.ready words reversed)
      (some (.done (reversed.reverse ++ words.map oracle))) (transportBound words)) := by
  induction words generalizing reversed with
  | nil =>
    simp only [transportBound, List.map_nil, List.append_nil]
    exact one rfl
  | cons word words ih =>
    have send := sending_lift oracle words reversed word
    have next := ih (oracle word :: reversed)
    have run := thenRun (thenRun (thenRun (one (a := .ready (word :: words) reversed) rfl) send)
      (one (b := .ready words (oracle word :: reversed)) rfl)) next
    simpa only [List.reverse_cons, List.singleton_append, List.append_assoc, List.map_cons, transportBound] using run

theorem transport_bound_le (words : List (List Bool)) (bound : Nat) (h : ∀ w ∈ words, w.length ≤ bound) :
    transportBound words ≤ 1 + words.length * (2 * (bound + 1) + 3) := by
  induction words with
  | nil => simp [transportBound]
  | cons word words ih =>
    have hb := h word List.mem_cons_self
    have ht := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    simp only [transportBound, List.length_cons]
    rw [Nat.succ_mul words.length]
    omega

theorem timed_simulator_transport {coins slots : Nat} (sim : TimedSimulator coins slots) (word : List Bool) (tape : Fin coins → Bool) :
    Nonempty (EvalsToInTime (step answerBit) (.ready (List.ofFn (sim.simulator.query word tape)) [])
      (some (.done (List.ofFn fun i => answerBit (sim.simulator.query word tape i))))
      (1 + slots * (2 * (sim.queryLength.eval word.length + 1) + 3))) := by
  let words := List.ofFn (sim.simulator.query word tape)
  have hbound := transport_bound_le words (sim.queryLength.eval word.length) (by
    intro w hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    exact sim.queriesBounded word tape i)
  obtain ⟨result⟩ := run_batch_transport answerBit words []
  simp only [List.reverse_nil, List.nil_append, words, List.map_ofFn, Function.comp_def] at result
  exact ⟨⟨result.toEvalsTo, result.steps_le_m.trans (by simpa only [words, List.length_ofFn] using hbound)⟩⟩

theorem timed_simulator_before {coins slots : Nat} (sim : TimedSimulator coins slots) (word : List Bool) (tape : Fin coins → Bool) :
    Nonempty (TM2OutputsInTime sim.before.machine (cast (congrArg List sim.before.inputBool.symm) (beforeInput word tape))
      (some (cast (congrArg List sim.before.outputBool.symm) (frameWords (List.ofFn (sim.simulator.query word tape)))))
      (sim.before.clock.eval (beforeInput word tape).length)) := by
  rw [← sim.generate]
  exact sim.before.runs _

theorem timed_simulator_after {coins slots : Nat} (sim : TimedSimulator coins slots) (word : List Bool) (tape : Fin coins → Bool)
    (answer : Fin slots → Bool) :
    Nonempty (TM2OutputsInTime sim.after.machine (cast (congrArg List sim.after.inputBool.symm) (afterInput word tape answer))
      (some (cast (congrArg List sim.after.outputBool.symm) [sim.simulator.output word tape answer]))
      (sim.after.clock.eval (afterInput word tape answer).length)) := by
  rw [← sim.finish]
  exact sim.after.runs _

theorem before_input_length {coins : Nat} (word : List Bool) (tape : Fin coins → Bool) :
    (beforeInput word tape).length = 2 * word.length + 1 + coins := by
  simp only [beforeInput, frame, List.length_append, ThresholdEncoding.unary_length, List.length_ofFn]
  omega

theorem after_input_length {coins slots : Nat} (word : List Bool) (tape : Fin coins → Bool) (reply : Fin slots → Bool) :
    (afterInput word tape reply).length = 2 * word.length + 1 + coins + slots := by
  simp only [afterInput, frame, List.length_append, ThresholdEncoding.unary_length, List.length_ofFn]
  omega

private theorem read_word_blocks_frame (words : List (List Bool)) :
    readWordBlocks words.length (words.flatMap fun w => ThresholdEncoding.unary w.length ++ w) = some words := by
  induction words with
  | nil => rfl
  | cons word words ih =>
    simp [readWordBlocks, List.append_assoc, ih]

theorem read_frame_words (words : List (List Bool)) : readFrameWords (frameWords words) = some words := by
  simp only [readFrameWords, frameWords, ThresholdEncoding.readUnary_encode, bind, Option.bind_some, read_word_blocks_frame]

theorem read_generated_frame {coins slots : Nat} (sim : TimedSimulator coins slots) (word : List Bool) (tape : Fin coins → Bool) :
    readFrameWords (sim.before.generate (beforeInput word tape)) = some (List.ofFn (sim.simulator.query word tape)) := by
  rw [sim.generate, read_frame_words]

theorem nat_polynomial_eval_monotone (p : Polynomial Nat) : Monotone p.eval := by
  intro x y h
  simp only [Polynomial.eval_eq_sum, Polynomial.sum]
  exact Finset.sum_le_sum (fun k _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h k))

theorem timed_simulator_typed_output {coins slots : Nat} (sim : TimedSimulator coins slots)
    (maxInput : Nat) (word : List Bool) (tape : Fin coins → Bool) (hw : word.length ≤ maxInput) :
    (sim.simulator.typed (sim.queryLength.eval maxInput)).output word tape
      (fun i => circuitSATBit ((sim.simulator.typed (sim.queryLength.eval maxInput)).query word tape i)) =
        sim.simulator.output word tape (fun i => answerBit (sim.simulator.query word tape i)) :=
  typed_batch_output sim.simulator _ word tape
    (fun i => (sim.queriesBounded word tape i).trans (nat_polynomial_eval_monotone sim.queryLength hw))

end NPOracle.RawSATBatch
