import Theoretical.Machines.Circuits.CircuitEvalTMModel
import Theoretical.Rank.ActualRankEncodingModel

namespace NPOracle.FormulaCompilerTM

open Turing CircuitEvalTM

inductive Task where
  | negate
  | argument (disjunction : Bool)
  | neutral (disjunction : Bool)
  | gate | saveGate | readOutput | finishCircuit
  deriving DecidableEq, Fintype

inductive Operator where
  | boundary
  | reduce (disjunction : Bool)
  deriving DecidableEq, Fintype

inductive Stack where
  | source | code | pending | operators | width | scratch | outputIndex | program
  deriving DecidableEq

instance : Fintype Stack := Fintype.ofList
  [.source, .code, .pending, .operators, .width, .scratch, .outputIndex, .program]
  (by intro k; cases k <;> simp)

inductive Label where
  | readWidth | parse | resume | arity (disjunction : Bool) | reduce
  | index | skipWidth | restoreWidth
  | countGates | readOutputIndex | restoreOutputIndex | reverseCode
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .source => Bool
  | .code | .program => Token
  | .pending => Task
  | .operators => Operator
  | .width | .scratch | .outputIndex => Unit

structure Register where
  bit : Option Bool := none
  task : Option Task := none
  op : Option Operator := none
  token : Option Token := none
  present : Bool := false
  accepted : Bool := false
  deriving Fintype

def clear : Register := {}

abbrev Code := TM2.Stmt Alphabet Label Register

def jump (l : Label) : Code := .load (fun _ => clear) (.goto fun _ => l)

def reject : Code := .load (fun _ => clear) .halt

def readBit (onFalse onTrue : Code) : Code :=
  .pop .source (fun r b => { r with bit := b })
    (.branch (fun r => r.bit == some false) onFalse
      (.branch (fun r => r.bit == some true) onTrue reject))

def popWidth (present absent : Code) : Code :=
  .pop .width (fun r u => { r with present := u.isSome })
    (.branch (fun r => r.present) present absent)

def emit (token : Token) (l : Label) : Code := .push .code (fun _ => token) (jump l)

def accept : Code := .load (fun _ => { clear with accepted := true }) .halt

def beginGroup (d : Bool) : Code :=
  .push .pending (fun _ => .neutral d) (.push .operators (fun _ => .boundary) (jump (.arity d)))

def resumeGate : Code :=
  .branch (fun r => r.task == some .gate) (.push .pending (fun _ => .saveGate) (jump .parse))
    (.branch (fun r => r.task == some .saveGate) (.push .width (fun _ => ()) (emit .save .resume))
      (.branch (fun r => r.task == some .readOutput)
        (.push .source (fun _ => false) (jump .restoreOutputIndex))
        (.branch (fun r => r.task == some .finishCircuit) (jump .reverseCode) accept)))

/-- Compile one prefix-encoded formula with a unary width on its own stack.
The code stack receives the postfix tokens in reverse order so each emission
takes one push. The pending and operator stacks delimit nested fan-in gates. -/
def instructions : Label → Code
  | .readWidth =>
    readBit (jump .parse) (.push .width (fun _ => ()) (jump .readWidth))
  | .parse =>
    readBit
      (readBit (readBit (emit .zero .resume) (emit .one .resume))
        (readBit (jump .index) (.push .pending (fun _ => .negate) (jump .parse))))
      (readBit (readBit (beginGroup false) (beginGroup true)) reject)
  | .resume =>
    .pop .pending (fun r t => { r with task := t })
      (.branch (fun r => r.task == some .negate) (emit .neg .resume)
        (.branch (fun r => r.task == some (.argument false))
          (.push .operators (fun _ => .reduce false) (jump .parse))
          (.branch (fun r => r.task == some (.argument true))
            (.push .operators (fun _ => .reduce true) (jump .parse))
            (.branch (fun r => r.task == some (.neutral false)) (emit .one .reduce)
              (.branch (fun r => r.task == some (.neutral true)) (emit .zero .reduce)
                resumeGate)))))
  | .arity d =>
    readBit (jump .resume) (.push .pending (fun _ => .argument d) (jump (.arity d)))
  | .reduce =>
    .pop .operators (fun r op => { r with op := op })
      (.branch (fun r => r.op == some (.reduce false)) (emit .conj .reduce)
        (.branch (fun r => r.op == some (.reduce true)) (emit .disj .reduce)
          (.branch (fun r => r.op == some .boundary) (jump .resume) reject)))
  | .index =>
    readBit
      (popWidth (.push .scratch (fun _ => ()) (emit .read .skipWidth)) reject)
      (popWidth (.push .scratch (fun _ => ()) (jump .index)) reject)
  | .skipWidth =>
    popWidth (.push .scratch (fun _ => ()) (emit .skip .skipWidth)) (emit .endIndex .restoreWidth)
  | .restoreWidth =>
    .pop .scratch (fun r u => { r with present := u.isSome })
      (.branch (fun r => r.present) (.push .width (fun _ => ()) (jump .restoreWidth)) (jump .resume))
  | .countGates =>
    readBit (jump .readOutputIndex) (.push .pending (fun _ => .gate) (jump .countGates))
  | .readOutputIndex =>
    readBit (jump .resume) (.push .outputIndex (fun _ => ()) (jump .readOutputIndex))
  | .restoreOutputIndex =>
    .pop .outputIndex (fun r u => { r with present := u.isSome })
      (.branch (fun r => r.present) (.push .source (fun _ => true) (jump .restoreOutputIndex)) (jump .index))
  | .reverseCode =>
    .pop .code (fun r c => { r with token := c })
      (.branch (fun r => r.token.isSome) (.push .program (fun r => r.token.getD .zero) (jump .reverseCode)) accept)

def machine : FinTM2 where
  K := Stack
  k₀ := .source
  k₁ := .code
  Γ := Alphabet
  Λ := Label
  main := .readWidth
  σ := Register
  initialState := clear
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

abbrev Cfg := machine.Cfg

structure Stacks where
  source : List Bool := []
  code : List Token := []
  pending : List Task := []
  operators : List Operator := []
  width : List Unit := []
  scratch : List Unit := []
  outputIndex : List Unit := []
  program : List Token := []

def config (l : Option Label) (reg : Register) (s : Stacks) : Cfg :=
  ⟨l, reg, fun k => match k with
    | .source => s.source | .code => s.code | .pending => s.pending
    | .operators => s.operators | .width => s.width | .scratch => s.scratch
    | .outputIndex => s.outputIndex | .program => s.program⟩

def ready (l : Label) (s : Stacks) : Cfg := config (some l) clear s

def formulaInput {n : Nat} (p : UnboundedFormula (Fin n)) (suffix : List Bool) : List Bool :=
  ThresholdEncoding.unary n ++ ThresholdEncoding.encodeFormula p ++ suffix

def formulaStart {n : Nat} (bits : List Bool) : Cfg :=
  ready .parse { source := bits, width := List.replicate n () }

def formulaFinal {n : Nat} (p : UnboundedFormula (Fin n)) (suffix : List Bool) : Cfg :=
  config none { clear with accepted := true }
    { source := suffix, width := List.replicate n (), code := (formulaCode p.lower).reverse }

/-- The caller supplies the number of circuit inputs as a unary width stack.
The raw circuit begins with its gate count and output wire index. -/
def circuitStart (n : Nat) (bits : List Bool) : Cfg :=
  ready .countGates { source := bits, width := List.replicate n (), pending := [.readOutput, .finishCircuit] }

def circuitFinal {n : Nat} (C : BooleanCircuit n) (suffix : List Bool) : Cfg :=
  config none { clear with accepted := true }
    { source := suffix, width := List.replicate (n + C.gateCount) (), program := circuitCode C }

def circuitParseBudget (width bits : Nat) : Nat :=
  (2 * (width + bits) + 10) * (bits + 1) + 2 * width

def circuitTokenBudget (width bits : Nat) : Nat :=
  2 * width + (width + bits + 2) * (3 * bits + 1) + bits + (width + bits)

def circuitCompileBudget (width bits : Nat) : Nat :=
  circuitParseBudget width bits + circuitTokenBudget width bits + 2

end NPOracle.FormulaCompilerTM
