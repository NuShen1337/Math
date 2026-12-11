import Theoretical.Hierarchy.Field.ConstructedResidueCheckerModel
import Theoretical.Hierarchy.Field.GateArithmetizationModel

open scoped BigOperators

namespace NPOracle.BinaryResidue

open LocalArithmetization LocalArithmetization.CoordinateCircuit BinarySumCheckField

noncomputable def circuitParity {n : Nat} (C : BooleanCircuit n) : Bool :=
  (((∑ v : Fin n → Bool, indicator (C.eval v = true) 1) % 2) == 1)

def gateCheckerRounds {w : Nat} (C : GateCircuit (0 + w)) : Nat := w + C.gateCount

abbrev GateCheckerTape {w : Nat} (C : GateCircuit (0 + w)) :=
  Fin (gateCheckerRounds C) → Coefficients (width (gateCheckerRounds C) (degreeBound C.constraints))

def gateCheckerClaim {w : Nat} (C : GateCircuit (0 + w)) (candidate : ParityCircuitOracle) :
    Coefficients (width (gateCheckerRounds C) (degreeBound C.constraints)) :=
  if candidate (0 + w) C.toCircuit then oneCoeffs _ else fun _ => 0

/-- Ask the candidate for the input circuit's parity, then verify that
initial claim using the actual parameterized coefficient checker. -/
def checkParityGateCircuit {w : Nat} (C : GateCircuit (0 + w)) (candidate : ParityCircuitOracle)
    (tape : GateCheckerTape C) : Bool :=
  (runConstructedChecker C.constraints (gateCheckerRounds C) candidate [] tape (gateCheckerClaim C candidate)).getD false

end NPOracle.BinaryResidue
