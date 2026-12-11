import Theoretical.Rank.RankComplexityModel
import Theoretical.Machines.Core.ClockedTM2TilingModel
import Theoretical.Hierarchy.Toda.TodaSharpBitsModel

namespace NPOracle.NondeterministicTime.Diagonal

open GridTiling GridTiling.TapeMachine.BinaryClock
open TodaExistential.Timed.CountAccess ClockedTM2Budget.Input

/-- The input carries a length-delimited tile header and a unary
instruction depth. The entire input, including any padding, is the
data passed to the simulated machine. The exponent is its length. -/
def universalWord (x : List Bool) :=
  let t := argument x
  let head := t.take (index x)
  let depth := index (t.drop (index x))
  head ++ (counterSideWord (paddedFrame depth x.length x)).getD []

def Universal (x : List Bool) := TilingLanguage (universalWord x)

def Opposite (x : List Bool) := ¬ Universal x

end NPOracle.NondeterministicTime.Diagonal
