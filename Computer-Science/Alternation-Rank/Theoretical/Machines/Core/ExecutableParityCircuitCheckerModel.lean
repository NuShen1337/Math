import Theoretical.Rank.ActualRankEncodingModel
import Theoretical.Hierarchy.Advice.BoundedFanInCompilerModel
import Theoretical.Machines.Core.ExecutableParityGateCheckerModel

namespace NPOracle.BinaryResidue

open LocalArithmetization LocalArithmetization.BoundedFanInCompiler
  LocalArithmetization.CoordinateCircuit

/-- Use the candidate's answer on the original circuit whenever the
bounded fan-in circuit with the same input arity is queried. Circuit codes
provide the executable equality test. -/
def originalCircuitOracle {w : Nat} (C : BooleanCircuit (0 + w))
    (candidate : ParityCircuitOracle) : ParityCircuitOracle :=
  fun n Q =>
    if n = 0 + w ∧ ActualRankEncoding.encodeCircuit Q = ActualRankEncoding.encodeCircuit (lowerCircuit C).toCircuit
    then candidate (0 + w) C
    else candidate n Q

abbrev CircuitCheckerTape {w : Nat} (C : BooleanCircuit (0 + w)) := GateCheckerTape (lowerCircuit C)

/-- Check the supplied candidate's answer on an arbitrary Boolean circuit. -/
def checkParityCircuit {w : Nat} (C : BooleanCircuit (0 + w)) (candidate : ParityCircuitOracle)
    (tape : CircuitCheckerTape C) : Bool :=
  checkParityGateCircuit (lowerCircuit C) (originalCircuitOracle C candidate) tape

end NPOracle.BinaryResidue
