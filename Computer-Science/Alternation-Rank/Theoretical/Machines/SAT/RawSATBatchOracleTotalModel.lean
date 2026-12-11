import Theoretical.Machines.SAT.RawSATBatchOracleTMModel

namespace NPOracle.RawSATBatchOracleTM

def frameOutput (oracle : List Bool → Bool) (input : List Bool) : List Bool :=
  match RawSATBatch.readFrameWords input with
  | some queries => queries.map oracle
  | none => []

noncomputable def totalClock : Polynomial Nat := 6 * Polynomial.X + 3

end NPOracle.RawSATBatchOracleTM
