import Theoretical.Tiling.TilingBinaryClockInputModel
import Theoretical.Machines.Core.BinaryWordModel

namespace NPOracle.GridTiling.TapeMachine.BinaryClock

def initialSideDigits (bits : List Bool) : List Bool := true :: (bits ++ [true])

/-- Decrement the half-side accumulator once for each one in the input. -/
def settleSide (digits : List Bool) : List Bool → Option (List Bool)
  | [] => some digits
  | false :: rest => settleSide digits rest
  | true :: rest => (BinaryWord.decrement digits).bind fun next => settleSide next rest

/-- The side field is big-endian. The last zero doubles the accumulator. -/
def counterSideWord (bits : List Bool) : Option (List Bool) :=
  (settleSide (initialSideDigits bits) bits.reverse).map fun digits => digits.reverse ++ [false]

end NPOracle.GridTiling.TapeMachine.BinaryClock
