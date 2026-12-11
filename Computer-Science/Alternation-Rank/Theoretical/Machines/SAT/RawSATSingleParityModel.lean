import Theoretical.Machines.SAT.RawSATIsolationModel
import Theoretical.Hierarchy.Advice.ParityBatchOneQueryModel

namespace NPOracle.ParityIsolation

def rawIsolationSingle (word : List Bool) (tape : Coin word.length → Bool) : List Bool :=
  ParityBatchOneQuery.compressWords (rawIsolationBatch word tape).get

def singleQuerySizeBound (inputLength : Nat) : Nat :=
  let slots := 9 * (inputLength + 3)
  let limit := querySizeBound ((inputLength + 7) ^ 2)
  let witnessWidth := slots * (limit + 3)
  2 * witnessWidth + 4 + (5 + witnessWidth) * (3 + slots * (14 + 11 * (limit + 1)))

end NPOracle.ParityIsolation
