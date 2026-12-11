import Theoretical.Hierarchy.Advice.ParityIsolationCircuitModel

namespace NPOracle.ParityIsolation

/-- Give each candidate width its own affine tape. The height of each
rectangular block is determined by the public width, never by the instance. -/
abbrev WidthTape (n : Nat) := (k : Fin (n + 3)) → Tape n k.val

abbrev BatchTape (n : Nat) := Fin 9 → WidthTape n

def widthQueries {n : Nat} (circuit : BooleanCircuit n) (tape : WidthTape n) : List (List Bool) :=
  List.ofFn fun k => isolationQuery circuit (tape k)

def batchQueries {n : Nat} (circuit : BooleanCircuit n) (tape : BatchTape n) : List (List Bool) :=
  (List.ofFn tape).flatMap (widthQueries circuit)

def widthOutput {n : Nat} (circuit : BooleanCircuit n) (oracle : List Bool → Bool) (tape : WidthTape n) : Bool :=
  (widthQueries circuit tape).any oracle

def batchOutput {n : Nat} (circuit : BooleanCircuit n) (oracle : List Bool → Bool) (tape : BatchTape n) : Bool :=
  (batchQueries circuit tape).any oracle

end NPOracle.ParityIsolation
