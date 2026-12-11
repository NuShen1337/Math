import Theoretical.Machines.SAT.RawSATBatchMachineModel
import Theoretical.Machines.SAT.RawSATBatchTimedReply
import Theoretical.Machines.BitOracle.BitOracleAppendInput
import Theoretical.Machines.SAT.RawSATFrameEncoding

namespace NPOracle.RawSATBatch

open Turing ThresholdEncoding

theorem frame_output_length (oracle : List Bool → Bool) (input : List Bool) :
    (RawSATBatchOracleTM.frameOutput oracle input).length ≤ input.length := by
  unfold RawSATBatchOracleTM.frameOutput
  split
  · rename_i words parsed
    rw [List.length_map, read_frame_exact parsed, frameWords, List.length_append, unary_length]
    omega
  · simp

private theorem replies_length (g : SATQueryCertificate.Generator) (input : List Bool) :
    (replies g input).length ≤ (BitMachineCompose.sizeBound (timedGenerator g)).eval input.length :=
  (frame_output_length answerBit (g.generate input)).trans (BitMachineCompose.output_length (timedGenerator g) input)

/-- The certified two-phase simulator is one finite SAT-oracle machine.
The deterministic postprocessor sees exactly the original framed word,
the original random tape, and the sequence of replies in batch order. -/
theorem timed_simulator_machine {coins slots : Nat} (sim : TimedSimulator coins slots) :
    ∃ time : Polynomial Nat, BitOracleTime.ComputesIn (simulatorMachine sim) CircuitSATGeneratorTM.SAT time
      (simulatorValue sim) ∧
      ∀ word tape, simulatorValue sim (beforeInput word tape) =
        [sim.simulator.output word tape (fun i => answerBit (sim.simulator.query word tape i))] := by
  obtain ⟨oracleTime, execution, answers⟩ := timed_simulator_replies sim
  have run := BitOracleAppendInput.polynomial_append_input (replyMachine sim.before) CircuitSATGeneratorTM.SAT
    oracleTime (BitMachineCompose.sizeBound (timedGenerator sim.before)) execution (replies_length sim.before)
    sim.before.inputBool (show Bool = Bool from rfl) rfl rfl (timedGenerator sim.after) sim.after.inputBool rfl
  refine ⟨_, run, fun word tape => ?_⟩
  unfold simulatorValue
  rw [answers]
  have framed : beforeInput word tape ++ (List.ofFn fun i =>
        answerBit (sim.simulator.query word tape i)) =
      afterInput word tape (fun i => answerBit (sim.simulator.query word tape i)) := by
    simp [beforeInput, afterInput, SATQueryCertificate.frame, List.append_assoc]
  rw [framed, sim.finish]

end NPOracle.RawSATBatch
