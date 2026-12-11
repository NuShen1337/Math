import Theoretical.Machines.Core.BinaryWordModel

namespace NPOracle.OracleDiagonal.LayerThresholdBits

/-- The width-limited subtraction writes one result bit per cell. Any
unconsumed high digits stay on their own tape for the overflow check. -/
structure Subtraction where
  digits : List Bool
  high : List Bool
  borrow : Bool

def subtract : Nat → Bool → List Bool → Subtraction
  | 0, borrow, bits => ⟨[], bits, borrow⟩
  | width + 1, borrow, bits =>
    let bit := bits.headD false
    let rest := subtract width (borrow && !bit) bits.tail
    ⟨(bit != borrow) :: rest.digits, rest.high, rest.borrow⟩

end NPOracle.OracleDiagonal.LayerThresholdBits
