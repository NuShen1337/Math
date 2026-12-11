import Theoretical.Hierarchy.Field.ResidueQueryRuntimeModel
import Theoretical.Hierarchy.Field.CoordinateCheckerResourcesModel

namespace NPOracle.ResidueQueryRuntime

def invocationWordBound (h length : Nat) : Nat :=
  let n := length * h
  2 * n + (n + 3) * (3 * (1 + 2 * h) + 1) + 1 + (n + 1)

def runtimeClockBound (h length wordBound : Nat) : Nat :=
  3 * (wordBound * (1 + invocationWordBound h length)) + 2 * (wordBound * invocationWordBound h length) + 2 + 1 +
    ((wordBound * BinaryResidue.historyCompareClock h length + 1) + 1 + (2 * wordBound + 2) + 1) + 1

end NPOracle.ResidueQueryRuntime
