import Theoretical.Machines.SAT.RawSATBatchMachine
import Theoretical.Machines.SAT.RawSATBatchOracleTrace
import Theoretical.Machines.BitOracle.BitOraclePrecomposeTrace

namespace NPOracle.RawSATBatch

open Turing StateTransition BitOracleTime Polynomial

private theorem characteristic_predicate (oracle : List Bool → Bool) :
    characteristic (fun word => oracle word = true) = oracle := by
  funext word
  change @decide (oracle word = true) (Classical.propDecidable _) = oracle word
  cases eq : oracle word
  · exact @decide_eq_false _ (Classical.propDecidable _) (by simp)
  · exact @decide_eq_true _ (Classical.propDecidable _) (by simp)

theorem trace_replies (g : SATQueryCertificate.Generator) (oracle : List Bool → Bool) :
    ∃ batch, TracedComputesIn (replyMachine g) oracle (replyTime g) (repliesWith oracle g) batch ∧
      ∀ input words, readFrameWords (g.generate input) = some words → batch input = words := by
  let front := timedGenerator g
  let back := RawSATBatchOracleTM.machine
  let language := fun word => oracle word = true
  have plain := BitOraclePrecompose.polynomial_precompose front back language RawSATBatchOracleTM.totalClock
    (RawSATBatchOracleTM.frame_oracle_total language)
  obtain ⟨fallback, fallbackTrace⟩ := plain.exists_trace
  have oracleMatches : characteristic language = oracle := characteristic_predicate oracle
  rw [oracleMatches] at fallbackTrace
  let batch := fun bits => (readFrameWords (g.generate bits)).getD (fallback bits)
  refine ⟨batch, ?_, ?_⟩
  · intro bits
    cases parsed : readFrameWords (g.generate bits) with
    | none =>
      have none : batch bits = fallback bits := by simp [batch, parsed]
      rw [none]
      exact fallbackTrace bits
    | some words =>
      let input := bits.map front.inputAlphabet.symm
      let mid := g.generate bits
      let fin := haltList RawSATBatchOracleTM.base (words.map oracle)
      have same := read_frame_exact parsed
      have loaded : initList back.base (mid.map back.inputAlphabet.symm) =
          initList RawSATBatchOracleTM.base (frameWords words) := by
        have normalized : mid.map back.inputAlphabet.symm = mid := List.map_id mid
        exact congrArg (fun raw : List Bool => initList RawSATBatchOracleTM.base raw) (normalized.trans same)
      have queryRun : TraceWithin (back.step oracle) back.queryAt
          (initList back.base (mid.map back.inputAlphabet.symm)) fin (RawSATBatchOracleTM.frameClock words) words :=
        loaded.symm ▸ RawSATBatchOracleTM.frame_oracle_trace oracle words
      have combined := BitOraclePrecompose.precompose_trace (A := front.tm) (B := back) (oracle := oracle)
        (input := front.inputAlphabet) (output := front.outputAlphabet)
        input mid fin rfl (front.time.eval bits.length) (RawSATBatchOracleTM.frameClock words) words
        (front.outputsFun bits) queryRun
      have framingTime := frame_oracle_clock_raw_bits words
      rw [← same] at framingTime
      have midLength : mid.length ≤ (generatorSize g).eval bits.length := BitMachineCompose.output_length front bits
      have time : front.time.eval bits.length + RawSATBatchOracleTM.frameClock words + 2 * mid.length + 4 ≤
          (replyTime g).eval bits.length := by
        simp only [replyTime, RawSATBatchOracleTM.totalClock, eval_add, eval_mul, eval_C, eval_comp, eval_X,
          eval_ofNat]
        change g.clock.eval bits.length + RawSATBatchOracleTM.frameClock words + 2 * mid.length + 4 ≤ _
        change RawSATBatchOracleTM.frameClock words ≤ 6 * mid.length + 1 at framingTime
        omega
      have yes : batch bits = words := by simp [batch, parsed]
      refine ⟨BitOraclePrecompose.finished front.tm back fin, ?_, rfl, ?_⟩
      · rw [yes]
        exact combined.widen time
      · have read := BitOraclePrecompose.second_stack (A := front.tm) (B := back) fin back.base.k₁
        have outputAt : fin.stk back.base.k₁ = words.map oracle :=
          BitMachineCompose.halt_at RawSATBatchOracleTM.base (words.map oracle)
        change ((BitOraclePrecompose.finished front.tm back fin).stk (.inr (some back.base.k₁))).map id =
          repliesWith oracle g bits
        have tape : (BitOraclePrecompose.finished front.tm back fin).stk (.inr (some back.base.k₁)) = words.map oracle :=
          read.trans outputAt
        simpa only [List.map_id, repliesWith, RawSATBatchOracleTM.frameOutput, parsed] using tape
  · intro input words someWords
    simp [batch, someWords]

/-- For every choice of oracle, the actual full machine issues precisely
the same precomputed batch on each encoded word and random tape. The
same polynomial clock applies to all choices of oracle. -/
theorem timed_simulator_trace {coins slots : Nat} (sim : TimedSimulator coins slots)
    (oracle : List Bool → Bool) :
    ∃ batch, TracedComputesIn (simulatorMachine sim) oracle (simulatorTime sim) (simulatorValueWith sim oracle) batch ∧
      ∀ word tape, batch (beforeInput word tape) = List.ofFn (sim.simulator.query word tape) ∧
        simulatorValueWith sim oracle (beforeInput word tape) =
          [sim.simulator.output word tape (fun i => oracle (sim.simulator.query word tape i))] := by
  obtain ⟨batch, valid, listed⟩ := trace_replies sim.before oracle
  have size : ∀ bits, (repliesWith oracle sim.before bits).length ≤ (generatorSize sim.before).eval bits.length := by
    intro bits
    exact (frame_output_length oracle (sim.before.generate bits)).trans
      (BitMachineCompose.output_length (timedGenerator sim.before) bits)
  have complete := BitOracleAppendInput.polynomial_append_input_trace (replyMachine sim.before) oracle
    (replyTime sim.before) (generatorSize sim.before) valid size sim.before.inputBool
    (show Bool = Bool from rfl) rfl rfl (timedGenerator sim.after) sim.after.inputBool rfl
  refine ⟨batch, complete, fun word tape => ⟨listed _ _ (read_generated_frame sim word tape), ?_⟩⟩
  unfold simulatorValueWith repliesWith
  rw [sim.generate, RawSATBatchOracleTM.frameOutput, read_frame_words]
  change sim.after.generate (beforeInput word tape ++ (List.ofFn (sim.simulator.query word tape)).map oracle) = _
  rw [List.map_ofFn]
  have framed : beforeInput word tape ++ (List.ofFn fun i => oracle (sim.simulator.query word tape i)) =
      afterInput word tape (fun i => oracle (sim.simulator.query word tape i)) := by
    simp [beforeInput, afterInput, SATQueryCertificate.frame, List.append_assoc]
  rw [show oracle ∘ sim.simulator.query word tape = fun i => oracle (sim.simulator.query word tape i) from rfl, framed]
  exact sim.finish _ _ _

end NPOracle.RawSATBatch
