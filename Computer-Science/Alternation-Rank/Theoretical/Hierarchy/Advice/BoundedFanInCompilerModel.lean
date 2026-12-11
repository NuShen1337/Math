import Theoretical.Hierarchy.Field.GateArithmetizationModel

namespace NPOracle.LocalArithmetization.BoundedFanInCompiler

structure Builder (n : Nat) where
  count : Nat
  gate : (i : Fin count) → Gate (n + i.val)

namespace Builder

variable {n : Nat}

def empty (n : Nat) : Builder n := ⟨0, fun i => i.elim0⟩

def appendGate (b : Builder n) (gate : Gate (n + b.count)) : Builder n where
  count := b.count + 1
  gate := Fin.lastCases (motive := fun i : Fin (b.count + 1) => Gate (n + i.val)) gate b.gate

def prefixValues (b : Builder n) (input : Fin n → Bool) : (k : Nat) → k ≤ b.count → Fin (n + k) → Bool
  | 0, _ => input
  | k + 1, hk =>
    let earlier := prefixValues b input k (Nat.le_of_succ_le hk)
    Fin.snoc earlier ((b.gate ⟨k, hk⟩).formula.eval earlier)

def values (b : Builder n) (input : Fin n → Bool) : Fin (n + b.count) → Bool :=
  b.prefixValues input b.count le_rfl

end Builder

structure Emission {n : Nat} (b : Builder n) where
  built : Builder n
  count_le : b.count ≤ built.count
  result : Fin (n + built.count)

namespace Emission

variable {n : Nat} {b : Builder n}

def readWire (emit : Emission b) (wire : Fin (n + b.count)) : Fin (n + emit.built.count) :=
  wire.castLE (Nat.add_le_add_left emit.count_le n)

def fromWire (wire : Fin (n + b.count)) : Emission b := ⟨b, le_rfl, wire⟩

def append (emit : Emission b) (gate : Gate (n + emit.built.count)) : Emission b :=
  ⟨emit.built.appendGate gate, emit.count_le.trans (Nat.le_succ _), Fin.last _⟩

def join (first : Emission b) (second : Emission first.built) : Emission b :=
  ⟨second.built, first.count_le.trans second.count_le, second.result⟩

def binary (first : Emission b) (second : Emission first.built)
    (gate : {m : Nat} → Fin m → Fin m → Gate m) : Emission b :=
  first.join (second.append (gate (second.readWire first.result) second.result))

end Emission

def emitFormula {n k : Nat} : (b : Builder n) → (Fin k → Fin (n + b.count)) → BoolFormula (Fin k) → Emission b
  | b, _, .literal bit => ⟨b.appendGate (.literal bit), Nat.le_succ _, Fin.last _⟩
  | _, read, .input i => .fromWire (read i)
  | b, read, .neg p =>
    let e := emitFormula b read p
    e.append (.neg e.result)
  | b, read, .conj p q =>
    let e := emitFormula b read p
    e.binary (emitFormula e.built (fun i => e.readWire (read i)) q) Gate.and
  | b, read, .disj p q =>
    let e := emitFormula b read p
    e.binary (emitFormula e.built (fun i => e.readWire (read i)) q) Gate.or
  | b, read, .xor p q =>
    let e := emitFormula b read p
    e.binary (emitFormula e.built (fun i => e.readWire (read i)) q) Gate.xor

structure Prefix (n k : Nat) where
  built : Builder n
  wire : Fin (n + k) → Fin (n + built.count)

def lowerPrefix {n : Nat} (C : BooleanCircuit n) : (k : Nat) → k ≤ C.gateCount → Prefix n k
  | 0, _ => ⟨Builder.empty n, fun i => i⟩
  | k + 1, hk =>
    let previous := lowerPrefix C k (Nat.le_of_succ_le hk)
    let e := emitFormula previous.built previous.wire (C.gate ⟨k, hk⟩).lower
    ⟨e.built, Fin.snoc (fun i => e.readWire (previous.wire i)) e.result⟩

/-- Keep every original circuit wire as a reference into a finer circuit.
Lower each gate formula using only literal, unary, and binary gates. -/
def lowerCircuit {n : Nat} (C : BooleanCircuit n) : GateCircuit n :=
  let emitted := lowerPrefix C C.gateCount le_rfl
  ⟨emitted.built.count, emitted.built.gate, emitted.wire C.output⟩

end NPOracle.LocalArithmetization.BoundedFanInCompiler
