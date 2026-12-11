import Theoretical.Machines.SAT.RawSATBatchTimedReplyModel
import Theoretical.Machines.BitOracle.BitOraclePrecompose
import Theoretical.Machines.SAT.RawSATBatchOracleTotal

namespace NPOracle.RawSATBatch

open Turing

private theorem map_cast {A B : Type} (e : A = B) (bits : List B) :
    bits.map (Equiv.cast e).symm = cast (congrArg List e.symm) bits := by
  cases e
  simp

noncomputable def timedGenerator (g : SATQueryCertificate.Generator) :
    TM2ComputableInPolyTime id id g.generate where
  tm := g.machine
  inputAlphabet := Equiv.cast g.inputBool
  outputAlphabet := Equiv.cast g.outputBool
  time := g.clock
  outputsFun input := by
    change TM2OutputsInTime g.machine (input.map (Equiv.cast g.inputBool).symm)
      (some ((g.generate input).map (Equiv.cast g.outputBool).symm)) (g.clock.eval input.length)
    rw [map_cast, map_cast]
    exact Classical.choice (g.runs input)

/-- One finite SAT-oracle machine runs the timed query generator and
dispatches its frame, including an empty response to every invalid frame. -/
theorem computes_replies (g : SATQueryCertificate.Generator) :
    ∃ time : Polynomial Nat, BitOracleTime.ComputesIn (replyMachine g) CircuitSATGeneratorTM.SAT time (replies g) := by
  let run := BitOraclePrecompose.polynomial_precompose (timedGenerator g) RawSATBatchOracleTM.machine
    CircuitSATGeneratorTM.SAT RawSATBatchOracleTM.totalClock
    (RawSATBatchOracleTM.frame_oracle_total CircuitSATGeneratorTM.SAT)
  exact ⟨_, run⟩

/-- A certified simulator's actual SAT-oracle transducer returns the
ordered answers of the single batch on every input and random tape. -/
theorem timed_simulator_replies {coins slots : Nat} (sim : TimedSimulator coins slots) :
    ∃ time : Polynomial Nat, BitOracleTime.ComputesIn (replyMachine sim.before)
      CircuitSATGeneratorTM.SAT time (replies sim.before) ∧
      ∀ word tape, replies sim.before (beforeInput word tape) =
        List.ofFn (fun i => answerBit (sim.simulator.query word tape i)) := by
  obtain ⟨time, computes⟩ := computes_replies sim.before
  refine ⟨time, computes, fun word tape => ?_⟩
  unfold replies
  rw [sim.generate, RawSATBatchOracleTM.frameOutput, read_frame_words]
  change (List.ofFn (sim.simulator.query word tape)).map answerBit = _
  rw [List.map_ofFn]
  rfl

end NPOracle.RawSATBatch
