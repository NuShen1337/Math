import Theoretical.Tiling.TilingMachineStepModel

namespace NPOracle.GridTiling.TapeMachine.BinaryClock

inductive Symbol where
  | blank | marker | digit (value : Bool)
  deriving DecidableEq, Fintype

inductive Control where
  | start | carry | rewind
  deriving DecidableEq

instance : Fintype Control := Fintype.ofList [.start, .carry, .rewind] (by intro q; cases q <;> simp)

/-- The marker occupies cell zero, and the little-endian digits start in
cell one. After each carry, the head returns to the marker and turns right. -/
def command : Control → Symbol → Option (Instruction Control Symbol)
  | .start, .blank => some ⟨.marker, .carry, .right⟩
  | .carry, .digit true => some ⟨.digit false, .carry, .right⟩
  | .carry, .digit false | .carry, .blank => some ⟨.digit true, .rewind, .left⟩
  | .rewind, .digit bit => some ⟨.digit bit, .rewind, .left⟩
  | .rewind, .marker => some ⟨.marker, .carry, .right⟩
  | _, _ => none

def allowed (q : Control) (s : Symbol) (a : Instruction Control Symbol) : Bool :=
  decide (command q s = some a)

def increment : List Bool → List Bool
  | [] => [true]
  | false :: tail => true :: tail
  | true :: tail => false :: increment tail

def value : List Bool → Nat
  | [] => 0
  | bit :: tail => bit.toNat + 2 * value tail

def ones : List Bool → Nat
  | [] => 0
  | bit :: tail => bit.toNat + ones tail

def carryLength : List Bool → Nat
  | true :: tail => 1 + carryLength tail
  | _ => 0

/-- Count the carry steps, the turn after writing the first one, the
matching rewind steps and the turn back to the first digit. -/
def incrementTime (bits : List Bool) : Nat := 2 * carryLength bits + 2

def digitsAfter : Nat → List Bool
  | 0 => []
  | k + 1 => increment (digitsAfter k)

def elapsed : Nat → Nat
  | 0 => 1
  | k + 1 => elapsed k + incrementTime (digitsAfter k)

end NPOracle.GridTiling.TapeMachine.BinaryClock
