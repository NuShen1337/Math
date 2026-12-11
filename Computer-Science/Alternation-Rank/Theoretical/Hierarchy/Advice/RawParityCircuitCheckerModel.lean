import Theoretical.Machines.Core.ExecutableParityCircuitCheckerModel
import Theoretical.Hierarchy.Field.CertifiedCoordinateCheckerModel

namespace NPOracle.BinaryResidue

open LocalArithmetization LocalArithmetization.CoordinateCircuit

/-- The standalone query includes the arity before the circuit's internal
code. The internal code alone needs its arity from the enclosing record. -/
def encodeParityCircuit (q : CircuitQuery) : List Bool :=
  ThresholdEncoding.unary q.1 ++ ActualRankEncoding.encodeCircuit q.2

/-- Accept the canonical, complete encoding of a standalone query. -/
def readParityCircuit (word : List Bool) : Option CircuitQuery := do
  let (n, code) ← ThresholdEncoding.readUnary word
  let (circuit, _) ← ActualRankEncoding.readCircuit n code
  let query : CircuitQuery := ⟨n, circuit⟩
  if encodeParityCircuit query = word then pure query else none

def wordParityOracle (candidate : List Bool → Bool) : ParityCircuitOracle :=
  fun n circuit => candidate (encodeParityCircuit ⟨n, circuit⟩)

noncomputable def wordCircuitParity (word : List Bool) : Bool :=
  match readParityCircuit word with
  | none => false
  | some query => circuitParity query.2

def withNoFixedInputs {n : Nat} (circuit : BooleanCircuit n) : BooleanCircuit (0 + n) :=
  (Nat.zero_add n).symm ▸ circuit

def WordCheckerTapeFor : Option CircuitQuery → Type
  | none => Unit
  | some query => CircuitCheckerTape (withNoFixedInputs query.2)

instance (parsed : Option CircuitQuery) : Fintype (WordCheckerTapeFor parsed) := by
  cases parsed with
  | none => exact inferInstanceAs (Fintype Unit)
  | some q => exact inferInstanceAs (Fintype (CircuitCheckerTape (withNoFixedInputs q.2)))

abbrev WordCheckerTape (word : List Bool) := WordCheckerTapeFor (readParityCircuit word)

def checkParsedParityCircuit (word : List Bool) (candidate : List Bool → Bool) :
    (parsed : Option CircuitQuery) → WordCheckerTapeFor parsed → Bool
  | none, _ => !candidate word
  | some query, tape => checkParityCircuit (withNoFixedInputs query.2) (wordParityOracle candidate) tape

/-- Query a raw Boolean candidate program on the same input word whose
parity is checked. An invalid code is rejected by the parity language. -/
def checkWordParityCircuit (word : List Bool) (candidate : List Bool → Bool) (tape : WordCheckerTape word) : Bool :=
  checkParsedParityCircuit word candidate (readParityCircuit word) tape

end NPOracle.BinaryResidue
