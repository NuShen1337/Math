import Theoretical.Machines.SAT.RawSATBatchOracleTMModel
import Theoretical.Machines.BitOracle.BitOracleTraceModel

namespace NPOracle.RawSATBatchOracleTM

open BitOracleTime

abbrev TracesIn (oracle : List Bool → Bool) (a b : Cfg) (time : Nat) (queries : List (List Bool)) : Prop :=
  TraceWithin (machine.step oracle) machine.queryAt a b time queries

end NPOracle.RawSATBatchOracleTM
