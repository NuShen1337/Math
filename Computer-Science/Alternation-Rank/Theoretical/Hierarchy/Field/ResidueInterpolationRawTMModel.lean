import Theoretical.Hierarchy.Field.ResidueInterpolationTMModel
import Theoretical.Machines.Circuits.RawCircuitTMModel

namespace NPOracle.BinaryResidue

def interpolationRawWordBound (h D : Nat) : Nat :=
  let inputs := (D + 2) * h
  let gates := (D + 1) + (D + 1)
  2 * inputs + 1 + (inputs + 2 * gates + 2 + (5 + inputs + gates) * interpolationNodeBound h D)

def interpolationRawClock (h D : Nat) : Nat := 32 * (interpolationRawWordBound h D + 1) ^ 2

end NPOracle.BinaryResidue
