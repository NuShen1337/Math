import Theoretical.Hierarchy.Field.BinaryResidueCircuitModel
import Theoretical.Machines.BitOracle.BitWriterModel

namespace NPOracle.BinaryResidue.Uniform

open BinaryIrreducible BitEmit

def coeffs {n : Nat} (v : Coefficients n) := List.ofFn (vectorCode n v)

def entry (n i : Nat) : Coefficients n :=
  (vectorCode n).symm (binaryTranscript n i)

end NPOracle.BinaryResidue.Uniform
