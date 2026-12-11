import Theoretical.Hierarchy.Advice.ParityIsolationCoinsModel
import Theoretical.Machines.SAT.RawSATBatchModel

namespace NPOracle.ParityIsolation

def rawIsolationInput (word : List Bool) : BooleanCircuit word.length :=
  RawSATBatch.paddedCircuit word.length word

def rawIsolationBatch (word : List Bool) (tape : Coin word.length → Bool) : List (List Bool) :=
  batchQueries (rawIsolationInput word) (decodeCoinTape tape)

def rawIsolationAnswer (word : List Bool) (tape : Coin word.length → Bool) (oracle : List Bool → Bool) : Bool :=
  (rawIsolationBatch word tape).any oracle

def querySizeBound (originalLength : Nat) : Nat :=
  2 * (2 * originalLength + (originalLength + 2) ^ 2) + 3 +
    (5 + 2 * originalLength + (originalLength + 2) ^ 2) * (originalLength + 9 * (originalLength + 2) ^ 2)

end NPOracle.ParityIsolation
