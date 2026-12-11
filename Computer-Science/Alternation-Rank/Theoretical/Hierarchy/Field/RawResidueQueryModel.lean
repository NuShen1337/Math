import Theoretical.Hierarchy.Advice.RawParityCircuitCheckerModel
import Theoretical.Hierarchy.Field.ResidueQueryMachineModel
import Theoretical.Hierarchy.Field.CoordinateCheckerResourcesModel

namespace NPOracle.BinaryResidue

open LocalArithmetization LocalArithmetization.CoordinateCircuit

def rawResidueQuery {h : Nat} (free : Nat) (modulus : Coefficients h) (coord : Fin h)
    (cs : List Constraint) (history : List (Coefficients h)) : List Bool :=
  encodeParityCircuit ⟨_, compileResidue free modulus coord cs history⟩

/-- The arity prefix uses fixed template slots and requires no extra
queries to the historical comparison program. -/
def rawResidueTemplate {h : Nat} (free : Nat) (modulus : Coefficients h) (coord : Fin h)
    (cs : List Constraint) (historyLength : Nat) : List (QuerySlot h) :=
  fixedWord (ThresholdEncoding.unary (free + (cs.length + 1) * h)) ++
    residueQueryTemplate free modulus coord cs historyLength

def rawQueryWordBound (free gates h fieldSize : Nat) : Nat :=
  free + (gates + 1) * h + 1 + queryWordBound free gates h fieldSize

def rawQueryMachineClockBound (h historyLength wordBound : Nat) : Nat :=
  (wordBound * historyCompareClock h historyLength + 1) + 1 + (2 * wordBound + 2) + 1

end NPOracle.BinaryResidue
