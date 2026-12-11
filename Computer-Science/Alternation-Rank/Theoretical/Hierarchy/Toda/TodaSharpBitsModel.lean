import Theoretical.Hierarchy.Toda.TodaWitnessModel
import Theoretical.Machines.Core.TraceGeneratorModel
import Theoretical.Machines.BitOracle.BitValueOracleTimeModel

namespace NPOracle.TodaExistential.Timed

open BitOracleTime

namespace CountAccess

/-- A unary digit index, starting at zero for the low bit, followed by
the oracle input. A missing delimiter leaves the empty oracle input. -/
def index (s : List Bool) := (BitEmit.indexOnes.apply false s).length

def argument (s : List Bool) := s.drop (index s + 1)

def bit (f : List Bool → Nat) (s : List Bool) :=
  (f (argument s)).testBit (index s) = true

end CountAccess

/-- The bit-query version of an adaptive counting oracle. -/
def InPSharpBits (L : List Bool → Prop) :=
  ∃ f, InSharpP f ∧ ∃ (M : Machine) (p : Polynomial Nat),
    ComputesIn M (CountAccess.bit f) p (fun w => [characteristic L w])

end NPOracle.TodaExistential.Timed
