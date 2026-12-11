import Theoretical.Machines.Circuits.CircuitWorkModel
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Tactic.DeriveFintype

namespace NPOracle.CircuitEvalTM

open Turing

inductive Token where
  | zero | one | read | skip | endIndex | neg | conj | disj | xor | save | dropWire
  deriving DecidableEq

instance : Fintype Token := Fintype.ofList
  [.zero, .one, .read, .skip, .endIndex, .neg, .conj, .disj, .xor, .save, .dropWire]
  (by intro t; cases t <;> simp)

inductive Stack where
  | program | wires | results | displaced
  deriving DecidableEq

instance : Fintype Stack := Fintype.ofList [.program, .wires, .results, .displaced]
  (by intro k; cases k <;> simp)

inductive Label where
  | dispatch | lookup | restore
  deriving DecidableEq

instance : Fintype Label := Fintype.ofList [.dispatch, .lookup, .restore]
  (by intro l; cases l <;> simp)

abbrev Alphabet : Stack → Type
  | .program => Token
  | _ => Bool

structure Register where
  command : Option Token
  moved : Option Bool
  saved : Bool
  deriving Fintype

def clear : Register := ⟨none, none, false⟩

abbrev Code := TM2.Stmt Alphabet Label Register

def jump (label : Label) : Code :=
  .load (fun _ => clear) (.goto fun _ => label)

def onToken (tok : Token) (yes no : Code) : Code :=
  .branch (fun r => r.command = some tok) yes no

def pushLiteral (bit : Bool) : Code :=
  .push .results (fun _ => bit) (jump .dispatch)

def unaryCode (op : Bool → Bool) : Code :=
  .pop .results (fun r b => { r with moved := b })
    (.push .results (fun r => op (r.moved.getD false)) (jump .dispatch))

def binaryCode (op : Bool → Bool → Bool) : Code :=
  .pop .results (fun r b => { r with saved := b.getD false })
    (.pop .results (fun r b => { r with moved := b })
      (.push .results (fun r => op (r.moved.getD false) r.saved) (jump .dispatch)))

def saveCode : Code :=
  .pop .results (fun r b => { r with moved := b })
    (.push .wires (fun r => r.moved.getD false) (jump .dispatch))

/-- The wire stack stores the newest wire first. A read displaces the
preceding wires temporarily and restores them before returning its bit. -/
def instructions : Label → Code
  | .dispatch =>
    .pop .program (fun r c => { r with command := c })
      (onToken .zero (pushLiteral false)
        (onToken .one (pushLiteral true)
          (onToken .neg (unaryCode (!·))
            (onToken .conj (binaryCode (· && ·))
              (onToken .disj (binaryCode (· || ·))
                (onToken .xor (binaryCode Bool.xor)
                  (onToken .save saveCode
                    (onToken .read (jump .lookup)
                      (onToken .dropWire (.pop .wires (fun r _ => r) (jump .dispatch)) .halt)))))))))
  | .lookup =>
    .pop .program (fun r c => { r with command := c })
      (onToken .skip
        (.pop .wires (fun r b => { r with moved := b })
          (.push .displaced (fun r => r.moved.getD false) (jump .lookup)))
        (.peek .wires (fun _ b => { clear with saved := b.getD false }) (.goto fun _ => .restore)))
  | .restore =>
    .pop .displaced (fun r b => { r with moved := b })
      (.branch (fun r => r.moved.isSome)
        (.push .wires (fun r => r.moved.getD false)
          (.load (fun r => { clear with saved := r.saved }) (.goto fun _ => .restore)))
        (.push .results (fun r => r.saved) (jump .dispatch)))

def machine : FinTM2 where
  K := Stack
  k₀ := .program
  k₁ := .results
  Γ := Alphabet
  Λ := Label
  main := .dispatch
  σ := Register
  initialState := clear
  Γk₀Fin := (show Fintype Token from inferInstance)
  m := instructions

abbrev Cfg := machine.Cfg

def config (l : Option Label) (reg : Register) (program : List Token)
    (wires results displaced : List Bool) : TM2.Cfg Alphabet Label Register :=
  ⟨l, reg, fun k => match k with
    | .program => program | .wires => wires | .results => results | .displaced => displaced⟩

def ready (program : List Token) (wires results : List Bool) : Cfg :=
  config (some .dispatch) clear program wires results []

def readCode (index : Nat) : List Token :=
  Token.read :: List.replicate index Token.skip ++ [Token.endIndex]

def formulaCode {n : Nat} : BoolFormula (Fin n) → List Token
  | .literal b => [if b then .one else .zero]
  | .input i => readCode (n - 1 - i.val)
  | .neg p => formulaCode p ++ [.neg]
  | .conj p q => formulaCode p ++ formulaCode q ++ [.conj]
  | .disj p q => formulaCode p ++ formulaCode q ++ [.disj]
  | .xor p q => formulaCode p ++ formulaCode q ++ [.xor]

def gatesCode {n : Nat} (C : BooleanCircuit n) : (k : Nat) → k ≤ C.gateCount → List Token
  | 0, _ => []
  | k + 1, h => gatesCode C k (Nat.le_of_succ_le h) ++ formulaCode (C.gate ⟨k, h⟩).lower ++ [.save]

def circuitCode {n : Nat} (C : BooleanCircuit n) : List Token :=
  gatesCode C C.gateCount le_rfl ++ readCode (n + C.gateCount - 1 - C.output.val)

abbrev wireStore {n : Nat} (x : Transcript n) : List Bool := (List.ofFn x).reverse

def circuitStart {n : Nat} (C : BooleanCircuit n) (x : Transcript n) : Cfg :=
  ready (circuitCode C) (wireStore x) []

def circuitFinal {n : Nat} (C : BooleanCircuit n) (x : Transcript n) : Cfg :=
  config none clear [] (wireStore (C.values x C.gateCount le_rfl)) [C.eval x] []

/-- Load each input bit as a literal and save it as a wire. -/
def inputCode : List Bool → List Token
  | [] => []
  | b :: rest => (if b then Token.one else Token.zero) :: Token.save :: inputCode rest

/-- A single input word for the machine, followed by a cleanup of the wire stack. -/
def encodedCircuit {n : Nat} (C : BooleanCircuit n) (x : Transcript n) : List Token :=
  inputCode (List.ofFn x) ++ circuitCode C ++ List.replicate (n + C.gateCount) Token.dropWire

def circuitTime {n : Nat} (C : BooleanCircuit n) : Nat :=
  (2 * (n + C.gateCount) + 3) * (3 * C.formulaNodes) + C.gateCount + (2 * (n + C.gateCount) + 4)

/-- A circuit and its input word. Different invocations may have different input widths. -/
structure Invocation where
  width : Nat
  circuit : BooleanCircuit width
  input : Transcript width

def Invocation.code (job : Invocation) : List Token := encodedCircuit job.circuit job.input

def Invocation.value (job : Invocation) : Bool := job.circuit.eval job.input

def Invocation.time (job : Invocation) : Nat :=
  2 * job.width + (circuitTime job.circuit - 1) + (job.width + job.circuit.gateCount)

end NPOracle.CircuitEvalTM
