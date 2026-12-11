import Paper.RankPlanGenModel
import Theoretical.Hierarchy.Advice.BoundedFanInCompilerModel
import Theoretical.Rank.ActualRankEncodingModel

namespace NPOracle.RankPlanCircuit

open RankPlanGen RankTruncation RankCutPlan ThresholdEncoding SATQueryCertificate
  RawSATBatch LocalArithmetization LocalArithmetization.BoundedFanInCompiler

/-- A topologically ordered, shared-body Boolean circuit emitting a variable-length
bit string of length at most `width`. Each position `j` carries a positive wire
(`bit j = true`) and a negative wire (`bit j = false`); omitted positions fire neither. -/
structure WordCircuit (n width : Nat) where
  gateCount : Nat
  gate : (i : Fin gateCount) → UnboundedFormula (Fin (n + i.val))
  posWire : Fin width → Fin (n + gateCount)
  negWire : Fin width → Fin (n + gateCount)

/-- Bounded-fan-in (literal, copy, neg, and, or, xor) analogue of `WordCircuit`. -/
structure WordGateCircuit (n width : Nat) where
  gateCount : Nat
  gate : (i : Fin gateCount) → Gate (n + i.val)
  posWire : Fin width → Fin (n + gateCount)
  negWire : Fin width → Fin (n + gateCount)

namespace WordCircuit

def formulaNodes {n width : Nat} (C : WordCircuit n width) : Nat :=
  ((List.finRange C.gateCount).map fun i => (C.gate i).size).sum

def posCircuit {n width : Nat} (C : WordCircuit n width) (j : Fin width) : BooleanCircuit n :=
  ⟨C.gateCount, C.gate, C.posWire j⟩

def negCircuit {n width : Nat} (C : WordCircuit n width) (j : Fin width) : BooleanCircuit n :=
  ⟨C.gateCount, C.gate, C.negWire j⟩

def eval {n width : Nat} (C : WordCircuit n width) (x : Transcript n) : List Bool :=
  (List.finRange width).filterMap fun j =>
    if (C.posCircuit j).eval x then some true
    else if (C.negCircuit j).eval x then some false
    else none

/-- Self-delimiting binary encoding of a `WordCircuit` for P-uniformity. -/
def encode {n width : Nat} (C : WordCircuit n width) : List Bool :=
  unary C.gateCount ++ unary width ++
    ActualRankEncoding.encodeFields (fun j => unary (C.posWire j).val) ++
    ActualRankEncoding.encodeFields (fun j => unary (C.negWire j).val) ++
    ActualRankEncoding.encodeFields (fun i => encodeFormula (C.gate i))

/-- Lower the shared circuit body once into bounded-fan-in (`≤ 2`) gates. -/
def lower {n width : Nat} (C : WordCircuit n width) : WordGateCircuit n width :=
  match width, C with
  | 0, _ => ⟨0, fun i => i.elim0, Fin.elim0, Fin.elim0⟩
  | _ + 1, C =>
    let base := C.posCircuit ⟨0, Nat.succ_pos _⟩
    let pre := lowerPrefix base base.gateCount le_rfl
    ⟨pre.built.count, pre.built.gate, fun j => pre.wire (C.posWire j), fun j => pre.wire (C.negWire j)⟩

end WordCircuit

def WordGateCircuit.toWordCircuit {n width : Nat} (C : WordGateCircuit n width) :
    WordCircuit n width :=
  ⟨C.gateCount, fun i => (C.gate i).formula, C.posWire, C.negWire⟩

def WordGateCircuit.eval {n width : Nat} (C : WordGateCircuit n width) (x : Transcript n) :
    List Bool :=
  C.toWordCircuit.eval x

/-- An explicit `r`-round adaptive parallel oracle circuit following the balanced
schedule `roundBudget r m`. In round `t`, each of the `roundBudget r m t` query
generators reads only the `n`-bit input and the `prefixBudget r m t` replies from
strictly earlier rounds; after round `r - 1`, `output` reads the input and all
`totalBudget r m` replies. -/
structure BatchOracleCircuit (n r m : Nat) where
  width : (t : Fin r) → Fin (roundBudget r m t.val) → Nat
  query : (t : Fin r) → (j : Fin (roundBudget r m t.val)) →
    WordCircuit (n + prefixBudget r m t.val) (width t j)
  output : BooleanCircuit (n + totalBudget r m)

namespace BatchOracleCircuit

/-- Replies collected after the first `t` rounds of querying `O` on input `x`. -/
noncomputable def trace {n r m : Nat} (C : BatchOracleCircuit n r m)
    (O : List Bool → Prop) (x : Transcript n) : Nat → List Bool
  | 0 => []
  | t + 1 =>
    let prev := C.trace O x t
    if ht : t < r then
      let past : Transcript (prefixBudget r m t) := fun i => prev[i.val]?.getD false
      let replies := List.ofFn fun j : Fin (roundBudget r m t) =>
        BitOracleTime.characteristic O ((C.query ⟨t, ht⟩ j).eval (Fin.append x past))
      prev ++ replies
    else prev

noncomputable def eval {n r m : Nat} (C : BatchOracleCircuit n r m)
    (O : List Bool → Prop) (x : Transcript n) : Bool :=
  let full := C.trace O x r
  C.output.eval (Fin.append x fun i => full[i.val]?.getD false)

def totalGates {n r m : Nat} (C : BatchOracleCircuit n r m) : Nat :=
  (∑ t : Fin r, ∑ j : Fin (roundBudget r m t.val), (C.query t j).gateCount) +
    C.output.gateCount

def totalFormulaNodes {n r m : Nat} (C : BatchOracleCircuit n r m) : Nat :=
  (∑ t : Fin r, ∑ j : Fin (roundBudget r m t.val), (C.query t j).formulaNodes) +
    C.output.formulaNodes

/-- Total gate count after lowering every query circuit and the output circuit
to bounded-fan-in (`≤ 2`) `Gate` circuits. -/
def totalLoweredGates {n r m : Nat} (C : BatchOracleCircuit n r m) : Nat :=
  (∑ t : Fin r, ∑ j : Fin (roundBudget r m t.val), (C.query t j).lower.gateCount) +
    (lowerCircuit C.output).gateCount

/-- Replace every component circuit with its bounded-fan-in lowered equivalent. -/
def lowered {n r m : Nat} (C : BatchOracleCircuit n r m) : BatchOracleCircuit n r m where
  width := C.width
  query t j := (C.query t j).lower.toWordCircuit
  output := (lowerCircuit C.output).toCircuit

end BatchOracleCircuit

/-- Unary encoding of `(n, a, r, m)` for P-uniform circuit-family emission. -/
def quadInput (n a r m : Nat) : List Bool :=
  unary n ++ unary a ++ unary r ++ unary m

/-- Unary encoding of `(n, a, r, m, t)` for P-uniform round-level emission. -/
def roundKeyInput (n a r m t : Nat) : List Bool :=
  unary t ++ quadInput n a r m

/-- Unary encoding of `(n, a, r, m, t, j)` for P-uniform slot-level emission. -/
def slotKeyInput (n a r m t j : Nat) : List Bool :=
  unary j ++ roundKeyInput n a r m t

end NPOracle.RankPlanCircuit
