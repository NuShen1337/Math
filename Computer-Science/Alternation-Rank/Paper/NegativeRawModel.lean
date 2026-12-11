import Paper.NegativeSharpModel
import Paper.NegativePulseModel
import Theoretical.Hierarchy.Advice.RawParityWitnessModel

namespace NPOracle.NegativeRaw

open BinaryResidue

/-- The raw circuit verifier enforces zero padding up to the input length.
The last two bits select the 01 position of each four-word block. -/
def D : NegativeSharp.Output where
  width w := w.length + 2
  eval w := NegativePulse.output (rawParityWitness w)

end NPOracle.NegativeRaw
