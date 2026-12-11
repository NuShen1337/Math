import Theoretical.Machines.BitOracle.BitOracleAppendInputModel
import Theoretical.Machines.BitOracle.BitOracleTraceModel
import Theoretical.Machines.SAT.RawSATBatchTimedReplyModel

namespace NPOracle.RawSATBatch

open Polynomial

noncomputable def generatorSize (g : SATQueryCertificate.Generator) : Polynomial Nat :=
  X + g.clock * C (StackRunSize.machineBound g.machine)

noncomputable def replyTime (g : SATQueryCertificate.Generator) : Polynomial Nat :=
  g.clock + RawSATBatchOracleTM.totalClock.comp (generatorSize g) + C 2 * generatorSize g + C 4

noncomputable def simulatorTime {coins slots : Nat} (sim : TimedSimulator coins slots) : Polynomial Nat :=
  replyTime sim.before + sim.after.clock.comp (X + generatorSize sim.before) + C 4 * X + C 2 * generatorSize sim.before + C 11

def repliesWith (oracle : List Bool → Bool) (g : SATQueryCertificate.Generator) (input : List Bool) : List Bool :=
  RawSATBatchOracleTM.frameOutput oracle (g.generate input)

def simulatorMachine {coins slots : Nat} (sim : TimedSimulator coins slots) : BitOracleTime.Machine :=
  BitOracleAppendInput.machine (replyMachine sim.before) sim.after.machine sim.before.inputBool rfl
    sim.after.inputBool (Equiv.cast sim.after.outputBool)

noncomputable def simulatorValue {coins slots : Nat} (sim : TimedSimulator coins slots)
    (input : List Bool) : List Bool :=
  sim.after.generate (input ++ replies sim.before input)

def simulatorValueWith {coins slots : Nat} (sim : TimedSimulator coins slots)
    (oracle : List Bool → Bool) (input : List Bool) : List Bool :=
  sim.after.generate (input ++ repliesWith oracle sim.before input)

end NPOracle.RawSATBatch
