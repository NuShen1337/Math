import Theoretical.Hierarchy.Field.CertifiedCoordinateCheckerModel
import Theoretical.Rank.ActualRankEncodingModel

namespace NPOracle.LocalArithmetization.CoordinateCircuit

/-- Bit length of an encoded one-gate circuit, including its unary wire
indices, for a field-coordinate query with at most this many free slots. -/
def queryWordBound (remaining gates h fieldSize : Nat) : Nat :=
  let n := remaining + (gates + 1) * h
  let size := 5 + 2 * h + gates * (1 + fieldSize ^ 4 * (11 + 4 * h)) + fieldSize * (1 + 2 * h)
  n + 3 + (5 + n) * size

end NPOracle.LocalArithmetization.CoordinateCircuit
