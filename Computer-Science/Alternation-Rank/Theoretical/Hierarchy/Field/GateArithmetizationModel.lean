import Theoretical.Hierarchy.Field.LocalArithmetizationModel
import Theoretical.Machines.Circuits.BooleanCircuitModel

namespace NPOracle.LocalArithmetization

/-- The primitive bounded-fan-in gates used by the counting verifier. -/
inductive Gate (n : Nat) where
  | literal (value : Bool)
  | copy (input : Fin n)
  | neg (input : Fin n)
  | and (left right : Fin n)
  | or (left right : Fin n)
  | xor (left right : Fin n)

namespace Gate

variable {n : Nat}

def formula : Gate n → UnboundedFormula (Fin n)
  | .literal b => .literal b
  | .copy i => .input i
  | .neg i => .neg (.input i)
  | .and i j => .both (.input i) (.input j)
  | .or i j => .either (.input i) (.input j)
  | .xor i j => .xor (.input i) (.input j)

end Gate

def pinConstraint (wire : Nat) (value : Bool) : Constraint :=
  ⟨1, fun _ => wire, fun x => x 0 == value⟩

def unaryConstraint (input output : Nat) (op : Bool → Bool) : Constraint :=
  ⟨2, fun i => if i.val = 0 then input else output, fun x => x 1 == op (x 0)⟩

def binaryConstraint (left right output : Nat) (op : Bool → Bool → Bool) : Constraint :=
  ⟨3, fun i => if i.val = 0 then left else if i.val = 1 then right else output,
    fun x => x 2 == op (x 0) (x 1)⟩

def Gate.constraint {n : Nat} (output : Nat) : Gate n → Constraint
  | .literal b => pinConstraint output b
  | .copy i => unaryConstraint i.val output id
  | .neg i => unaryConstraint i.val output not
  | .and i j => binaryConstraint i.val j.val output Bool.and
  | .or i j => binaryConstraint i.val j.val output Bool.or
  | .xor i j => binaryConstraint i.val j.val output Bool.xor

/-- A circuit in topological order. Fresh output wires of distinct gates
make the legal internal extension unique for each input assignment. -/
structure GateCircuit (n : Nat) where
  gateCount : Nat
  gate : (j : Fin gateCount) → Gate (n + j.val)
  output : Fin (n + gateCount)

namespace GateCircuit

variable {n : Nat}

def toCircuit (C : GateCircuit n) : BooleanCircuit n :=
  ⟨C.gateCount, fun j => (C.gate j).formula, C.output⟩

def constraints (C : GateCircuit n) : List Constraint :=
  (List.ofFn fun j : Fin C.gateCount => (C.gate j).constraint (n + j.val)) ++ [pinConstraint C.output.val true]

end GateCircuit

end NPOracle.LocalArithmetization
