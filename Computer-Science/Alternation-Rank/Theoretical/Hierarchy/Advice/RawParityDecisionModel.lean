import Theoretical.Hierarchy.Field.RawResidueProtocolModel

namespace NPOracle.BinaryResidue

open LocalArithmetization LocalArithmetization.BoundedFanInCompiler
  LocalArithmetization.CoordinateCircuit

def redirectChallengeWord (original lowered query : List Bool) : List Bool :=
  if query = lowered then original else query

def checkParsedWordDecision (input : List Bool) :
    (parsed : Option CircuitQuery) → WordCheckerTapeFor parsed → OracleDecision (List Bool) Bool
  | none, _ => .ask input (fun answer => .result (!answer))
  | some q, tape =>
    let original := withNoFixedInputs q.2
    let lowered := lowerCircuit original
    let loweredWord := encodeParityCircuit ⟨_, lowered.toCircuit⟩
    .ask input fun proposed =>
      let decision := rawConstructedDecision lowered.constraints (gateCheckerRounds lowered) [] tape
        (if proposed then oneCoeffs _ else fun _ => 0)
      (decision.map (·.mapQueries (redirectChallengeWord input loweredWord))).getD (.result false)

/-- The first oracle instruction asks about the original word. The
subsequent finite-field calls ask only complete parity-circuit words. -/
def checkWordParityDecision (input : List Bool) (tape : WordCheckerTape input) : OracleDecision (List Bool) Bool :=
  checkParsedWordDecision input (readParityCircuit input) tape

end NPOracle.BinaryResidue
