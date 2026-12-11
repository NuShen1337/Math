import Theoretical.Tiling.TilingShallowModel
import Theoretical.Machines.Core.ThresholdEncodingModel

namespace NPOracle.GridTiling

variable {w d : Nat}

def thresholdInstance (T : Instance w d) (lastBit : Bool) : ThresholdEncoding.Instance where
  lastBit := lastBit
  queries := queryCount w d
  signs := compileSigns (standardLayout w d)
  formula := Shallow.outputFormula T
  threshold := 2 * (T.side * T.side)

def encodedTiling (T : Instance w d) (lastBit : Bool) : List Bool :=
  ThresholdEncoding.encodeInstance (thresholdInstance T lastBit)

end NPOracle.GridTiling
