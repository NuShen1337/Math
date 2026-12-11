import Theoretical.Hierarchy.Advice.ParityIsolationModel
import Theoretical.Hierarchy.Advice.RawParityCircuitCheckerModel

namespace NPOracle.ParityIsolation

def fieldBit (bit : Bool) : ZMod 2 := if bit then 1 else 0

def boolBit (value : ZMod 2) : Bool := decide (value = 1)

def assignmentVector {n : Nat} (x : Transcript n) : Vector n := fun i => fieldBit (x i)

def witnessSet {n : Nat} (circuit : BooleanCircuit n) : Finset (Vector n) :=
  Finset.univ.filter fun point => circuit.eval (fun i => boolBit (point i)) = true

def extend {n : Nat} (circuit : BooleanCircuit n) (gate : UnboundedFormula (Fin (n + circuit.gateCount))) :
    BooleanCircuit n where
  gateCount := circuit.gateCount + 1
  gate := Fin.lastCases (motive := fun i : Fin (circuit.gateCount + 1) => UnboundedFormula (Fin (n + i.val)))
    gate circuit.gate
  output := Fin.last _

def accumulate {n : Nat} (row : Row n) : List (Fin n) → BooleanCircuit n → BooleanCircuit n
  | [], circuit => circuit
  | i :: is, circuit =>
    let term := if boolBit (row.1 i) then .input (i.castAdd circuit.gateCount) else .literal false
    accumulate row is (extend circuit (.xor (.input circuit.output) term))

def appendRow {n : Nat} (circuit : BooleanCircuit n) (row : Row n) : BooleanCircuit n :=
  accumulate row (List.finRange n) (extend circuit (.literal (boolBit row.2)))

theorem accumulate_gate_count {n : Nat} (row : Row n) (is : List (Fin n)) (circuit : BooleanCircuit n) :
    (accumulate row is circuit).gateCount = circuit.gateCount + is.length := by
  induction is generalizing circuit with
  | nil => rfl
  | cons i rest ih => simp only [accumulate, ih, extend, List.length_cons]; omega

theorem append_row_gate_count {n : Nat} (circuit : BooleanCircuit n) (row : Row n) :
    (appendRow circuit row).gateCount = circuit.gateCount + (n + 1) := by
  simp only [appendRow, accumulate_gate_count, extend, List.length_finRange]; omega

def restrictRow {n : Nat} (circuit : BooleanCircuit n) (row : Row n) : BooleanCircuit n :=
  let checked := appendRow circuit row
  let earlier := circuit.output.castLE (Nat.add_le_add_left (by rw [append_row_gate_count]; omega) n)
  extend checked (.both (.input earlier) (.neg (.input checked.output)))

def restrictRows {n : Nat} : List (Row n) → BooleanCircuit n → BooleanCircuit n
  | [], circuit => circuit
  | row :: rows, circuit => restrictRows rows (restrictRow circuit row)

def restrictHash {n k : Nat} (circuit : BooleanCircuit n) (tape : Tape n k) : BooleanCircuit n :=
  restrictRows (List.ofFn tape) circuit

/-- Retain the arity, including unused variables, in the actual query word. -/
def isolationQuery {n k : Nat} (circuit : BooleanCircuit n) (tape : Tape n k) : List Bool :=
  BinaryResidue.encodeParityCircuit ⟨n, restrictHash circuit tape⟩

end NPOracle.ParityIsolation
