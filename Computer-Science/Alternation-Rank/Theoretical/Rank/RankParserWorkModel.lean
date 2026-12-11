import Theoretical.Rank.ActualRankWorkModel

namespace NPOracle.ThresholdEncoding

/-- Read a unary field, counting the inspected bits, including its delimiter. -/
def readUnaryWithWork : List Bool → Option (Nat × List Bool) × Nat
  | [] => (none, 0)
  | false :: rest => (some (0, rest), 1)
  | true :: rest =>
    let (result, work) := readUnaryWithWork rest
    (result.map (fun (n, suffix) => (n + 1, suffix)), work + 1)

mutual
  /-- Count inspections and dispatches, reserving four operations for the
  tag and wire or gate case. -/
  def readFormulaWithWork (n : Nat) (fuel : Nat) (bits : List Bool) :
      Option (UnboundedFormula (Fin n) × List Bool) × Nat :=
    match fuel, bits with
    | 0, _ => (none, 4)
    | _ + 1, false :: false :: b :: rest => (some (.literal b, rest), 4)
    | _ + 1, false :: true :: false :: rest =>
      let (wire, work) := readUnaryWithWork rest
      (wire.bind (fun (i, tail) => if h : i < n then some (.input ⟨i, h⟩, tail) else none), 4 + work)
    | fuel + 1, false :: true :: true :: rest =>
      let (child, work) := readFormulaWithWork n fuel rest
      (child.map (fun (p, tail) => (.neg p, tail)), 4 + work)
    | fuel + 1, true :: false :: disjunction :: rest =>
      let (arity, work) := readUnaryWithWork rest
      match arity with
      | none => (none, 4 + work)
      | some (count, body) =>
        let (children, childWork) := readArgumentsWithWork n fuel count body
        (children.map (fun (f, tail) => (if disjunction then .any f else .all f, tail)), 4 + work + childWork)
    | _ + 1, _ => (none, 4)
  termination_by (fuel, 0)

  def readArgumentsWithWork (n : Nat) (fuel : Nat) (count : Nat) (bits : List Bool) :
      Option ((Fin count → UnboundedFormula (Fin n)) × List Bool) × Nat :=
    match count with
    | 0 => (some (Fin.elim0, bits), 1)
    | count + 1 =>
      let (head, work) := readFormulaWithWork n fuel bits
      match head with
      | none => (none, 1 + work)
      | some (p, rest) =>
        let (children, tailWork) := readArgumentsWithWork n fuel count rest
        (children.map (fun (f, tail) => (Fin.cons p f, tail)), 1 + work + tailWork)
  termination_by (fuel, count + 1)
end

/-- Decode the trailing big-endian field with a single Horner pass. -/
def readNatStream (bits : List Bool) : Nat :=
  bits.foldl (fun acc bit => 2 * acc + if bit then 1 else 0) 0

end NPOracle.ThresholdEncoding

namespace NPOracle.ActualRankEncoding

open ThresholdEncoding (readUnaryWithWork readFormulaWithWork readNatStream readSigns)

/-- Sequentially read fields with dependent widths. The counter includes
the field dispatches, even when the next field rejects. -/
def readFieldsWithWork : {m : Nat} → {A : Fin m → Type} →
    ((i : Fin m) → List Bool → Option (A i × List Bool) × Nat) → List Bool →
      Option (((i : Fin m) → A i) × List Bool) × Nat
  | 0, _, _, bits => (some ((fun i => i.elim0), bits), 1)
  | m + 1, A, read, bits =>
    let (first, work) := read 0 bits
    match first with
    | none => (none, 1 + work)
    | some (head, rest) =>
      let (tail, tailWork) := readFieldsWithWork (A := fun i : Fin m => A i.succ)
        (fun i => read i.succ) rest
      (tail.map (fun (f, suffix) => (Fin.cons head f, suffix)), 1 + work + tailWork)

def countedGate (n : Nat) (code : List Bool) :
    Option (UnboundedFormula (Fin n) × List Bool) × Nat :=
  let ans := readFormulaWithWork n code.length code
  (ans.1, code.length + ans.2)

def readCircuitWithWork (n : Nat) (bits : List Bool) : Option (BooleanCircuit n × List Bool) × Nat :=
  let (head, countWork) := readUnaryWithWork bits
  match head with
  | none => (none, 2 + countWork)
  | some (count, rest) =>
    let (output, wireWork) := readUnaryWithWork rest
    match output with
    | none => (none, 2 + countWork + wireWork)
    | some (wire, body) =>
      if h : wire < n + count then
        let (gates, gateWork) := readFieldsWithWork (fun (i : Fin count) => countedGate (n + i.val)) body
        (gates.map (fun (f, tail) => (⟨count, f, ⟨wire, h⟩⟩, tail)), 2 + countWork + wireWork + gateWork)
      else (none, 2 + countWork + wireWork)

/-- Read the circuit encoding with counters for list traversal, parsing
dispatch and arithmetic updates. A binary-field update is one Horner step. -/
def readInstanceWithWork (bits : List Bool) : Option Instance × Nat :=
  let (header, headWork) := readUnaryWithWork bits
  match header with
  | none => (none, 2 + headWork)
  | some (n, rest) =>
    if 2 * (n * n) ≤ rest.length then
      let afterSigns := rest.drop (2 * (n * n))
      let headerWork := 2 + headWork + rest.length + 4 * (n * n)
      let (circuits, circuitWork) := readFieldsWithWork (fun (i : Fin n) => readCircuitWithWork i.val)
        afterSigns
      match circuits with
      | none => (none, headerWork + circuitWork)
      | some (localCircuit, afterLocals) =>
        let (out, outWork) := readCircuitWithWork n afterLocals
        (out.map (fun (outputCircuit, thresholdBits) =>
          ⟨n, readSigns n rest, localCircuit, outputCircuit, readNatStream thresholdBits⟩),
          headerWork + circuitWork + outWork +
            ((out.map (·.2.length)).getD 0))
    else (none, 2 + headWork + rest.length)

/-- Count parsing work before running the circuit and certificate checks. -/
def checkEncodingWithParserWork (input witness : List Bool) : Bool × Nat :=
  let (instanceRead, parseWork) := readInstanceWithWork input
  match instanceRead with
  | none => (false, parseWork)
  | some I =>
    let (decision, checkWork) := checkInstanceWithWork I witness
    (decision, parseWork + checkWork)

end NPOracle.ActualRankEncoding
