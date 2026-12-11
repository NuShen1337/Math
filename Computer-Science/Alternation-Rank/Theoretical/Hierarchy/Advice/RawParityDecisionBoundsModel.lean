import Theoretical.Hierarchy.Advice.RawParityDecisionModel

namespace NPOracle.BinaryResidue

open LocalArithmetization.BinarySumCheckField

def wordParityFieldCap (length : Nat) : Nat := 2 * target (4 * length) (9 * length + 1)

def wordParityQueryCountBound (length : Nat) : Nat :=
  1 + 4 * length * ((9 * length + 2) * wordParityFieldCap length)

def wordParityQueryLengthBound (length : Nat) : Nat :=
  length + rawQueryWordBound (4 * length) (3 * length + 1) (wordParityFieldCap length) (wordParityFieldCap length)

end NPOracle.BinaryResidue
