import Theoretical.Machines.BitOracle.BitOraclePrecomposeModel
import Theoretical.Machines.SAT.RawSATBatchOracleTotalModel

namespace NPOracle.RawSATBatch

open Turing

def replyMachine (generator : SATQueryCertificate.Generator) : BitOracleTime.Machine :=
  BitOraclePrecompose.machine generator.machine (Equiv.cast generator.inputBool)
    (Equiv.cast generator.outputBool) RawSATBatchOracleTM.machine

noncomputable def replies (generator : SATQueryCertificate.Generator) (input : List Bool) : List Bool :=
  RawSATBatchOracleTM.frameOutput answerBit (generator.generate input)

end NPOracle.RawSATBatch
