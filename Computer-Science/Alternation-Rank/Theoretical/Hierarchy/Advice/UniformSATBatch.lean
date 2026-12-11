import Theoretical.Hierarchy.Advice.UniformSATBatchModel
import Theoretical.Machines.SAT.RawSATBatchMachineTrace

namespace NPOracle.RawSATBatch

open Turing BitOracleTime Polynomial

theorem uniform_timed_trace (sim : UniformTimedSimulator) (oracle : List Bool → Bool) :
    ∃ batch, TracedComputesIn sim.machine oracle sim.rawTime (sim.value oracle) batch ∧
      ∀ word tape, batch (beforeInput word tape) = List.ofFn (sim.query word tape) ∧
        sim.value oracle (beforeInput word tape) =
          [sim.output word tape (fun i => oracle (sim.query word tape i))] := by
  obtain ⟨batch, valid, listed⟩ := trace_replies sim.before oracle
  have size : ∀ bits, (repliesWith oracle sim.before bits).length ≤ (generatorSize sim.before).eval bits.length := by
    intro bits
    exact (frame_output_length oracle (sim.before.generate bits)).trans
      (BitMachineCompose.output_length (timedGenerator sim.before) bits)
  have complete := BitOracleAppendInput.polynomial_append_input_trace (replyMachine sim.before) oracle
    (replyTime sim.before) (generatorSize sim.before) valid size sim.before.inputBool (show Bool = Bool from rfl)
    rfl rfl (timedGenerator sim.after) sim.after.inputBool rfl
  refine ⟨batch, complete, fun word tape => ⟨listed _ _ ?_, ?_⟩⟩
  · rw [sim.generate, read_frame_words]
  · unfold UniformTimedSimulator.value repliesWith
    rw [sim.generate, RawSATBatchOracleTM.frameOutput, read_frame_words]
    change sim.after.generate (beforeInput word tape ++ (List.ofFn (sim.query word tape)).map oracle) = _
    rw [List.map_ofFn]
    have framed : beforeInput word tape ++ (List.ofFn fun i => oracle (sim.query word tape i)) =
        afterInput word tape (fun i => oracle (sim.query word tape i)) := by
      simp [beforeInput, afterInput, SATQueryCertificate.frame, List.append_assoc]
    rw [show oracle ∘ sim.query word tape = fun i => oracle (sim.query word tape i) from rfl, framed]
    exact sim.finish _ _ _

noncomputable def uniformDecision (sim : UniformTimedSimulator) : PolynomialSATBatchDecision where
  machine := sim.machine
  coins := sim.coins
  time := sim.inputTime
  batch word tape := List.ofFn (sim.query word tape)
  output oracle word tape := sim.output word tape (fun i => oracle (sim.query word tape i))
  runs oracle word tape := by
    obtain ⟨_, actual, recorded⟩ := uniform_timed_trace sim oracle
    obtain ⟨terminal, run, halt, reads⟩ := actual (beforeInput word tape)
    obtain ⟨queryLog, readout⟩ := recorded word tape
    have timeEq : sim.inputTime.eval word.length = sim.rawTime.eval (beforeInput word tape).length := by
      simp only [UniformTimedSimulator.inputTime, eval_comp, eval_add, eval_mul, eval_C, eval_X, before_input_length]
    refine ⟨terminal, ?_, halt, reads.trans readout⟩
    rw [timeEq, ← queryLog]
    exact run

theorem bpp_with_sat_batch_of_uniform (sim : UniformTimedSimulator) (language : List Bool → Prop)
    (error : ∀ word, 3 * eventCount (Fin (sim.coins.eval word.length) → Bool) (fun tape =>
      sim.output word tape (fun i => answerBit (sim.query word tape i)) ≠ characteristic language word) ≤
      Fintype.card (Fin (sim.coins.eval word.length) → Bool)) :
    BPPWithSATBatch language :=
  ⟨uniformDecision sim, error⟩

theorem uniform_query_resources (sim : UniformTimedSimulator) {maxLength : Nat}
    (word : List Bool) (tape : Fin (sim.coins.eval word.length) → Bool) (fits : word.length ≤ maxLength) :
    let queries := List.ofFn (sim.query word tape)
    queries.length ≤ sim.slots.eval maxLength ∧
      (∀ query ∈ queries, query.length ≤ sim.queryLength.eval maxLength) ∧
      RawSATBatchOracleTM.frameClock queries ≤ 3 + sim.slots.eval maxLength * (4 * sim.queryLength.eval maxLength + 8) := by
  let queries := List.ofFn (sim.query word tape)
  have count : queries.length ≤ sim.slots.eval maxLength :=
    (List.length_ofFn (f := sim.query word tape)).trans_le (nat_polynomial_eval_monotone sim.slots fits)
  have lengths (q : List Bool) (h : q ∈ queries) : q.length ≤ sim.queryLength.eval maxLength := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
    exact (sim.queriesBounded word tape i).trans (nat_polynomial_eval_monotone sim.queryLength fits)
  exact ⟨count, lengths, (RawSATBatchOracleTM.frame_oracle_clock_le queries _ lengths).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ count) 3)⟩

end NPOracle.RawSATBatch
