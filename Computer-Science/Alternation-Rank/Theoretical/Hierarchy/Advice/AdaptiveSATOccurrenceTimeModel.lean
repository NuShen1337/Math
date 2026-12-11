import Theoretical.Hierarchy.Advice.AdaptiveSATBlocksModel
import Theoretical.Machines.SAT.SATWitnessOccurrenceTMModel

namespace NPOracle.AdaptiveSATBlocks

open SATQueryCertificate Polynomial

noncomputable def occurrenceTime (G : Generator) (coins calls : Polynomial Nat) : Polynomial Nat :=
  let frameSize := C 4 * X + C 2 * coins + calls + C 3
  let generated := (GeneratedSATWitnessTM.clock G).comp frameSize
  let width := G.queryClock.comp frameSize
  let work := frameSize + width + generated * C (StackRunSize.machineBound (GeneratedSATWitnessTM.machine G))
  C 9 * X + C 5 * coins + C 2 * calls + C 20 + generated +
    C (GeneratedSATWitnessCall.clearSlots G).length * (work + C 1)

end NPOracle.AdaptiveSATBlocks
