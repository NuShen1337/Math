import Theoretical.Machines.Circuits.FormulaCompilerTMModel

namespace NPOracle.RawCircuitTM

open Turing

inductive Stack where
  | compiler (stack : FormulaCompilerTM.Stack)
  | wires | results | displaced
  deriving DecidableEq, Fintype

inductive Label where
  | compile (label : FormulaCompilerTM.Label)
  | evaluate (label : CircuitEvalTM.Label)
  | handoff
  | inputWidth | inputBits | restoreWidth
  | cleanupWires | cleanupWidth
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .compiler k => FormulaCompilerTM.Alphabet k
  | _ => Bool

structure Register where
  compiler : FormulaCompilerTM.Register
  evaluator : CircuitEvalTM.Register
  bit : Option Bool := none
  present : Bool := false
  deriving Fintype

def clear : Register := ⟨FormulaCompilerTM.clear, CircuitEvalTM.clear, none, false⟩

abbrev Code := TM2.Stmt Alphabet Label Register

def evalStack : CircuitEvalTM.Stack → Stack
  | .program => .compiler .program
  | .wires => .wires
  | .results => .results
  | .displaced => .displaced

theorem evalAlphabet (k : CircuitEvalTM.Stack) :
    CircuitEvalTM.Alphabet k = Alphabet (evalStack k) := by cases k <;> rfl

/-- Reuse the compiler's instructions. Its halt enters the handoff, which
tests the compiler's acceptance flag before running the evaluator. -/
def liftCompiler : FormulaCompilerTM.Code → Code
  | .push k f q => .push (.compiler k) (fun r => f r.compiler) (liftCompiler q)
  | .peek k f q => .peek (.compiler k) (fun r b => { r with compiler := f r.compiler b }) (liftCompiler q)
  | .pop k f q => .pop (.compiler k) (fun r b => { r with compiler := f r.compiler b }) (liftCompiler q)
  | .load f q => .load (fun r => { r with compiler := f r.compiler }) (liftCompiler q)
  | .branch f a b => .branch (fun r => f r.compiler) (liftCompiler a) (liftCompiler b)
  | .goto f => .goto fun r => .compile (f r.compiler)
  | .halt => .goto fun _ => .handoff

/-- The evaluator reads the compiler's program stack directly. The three
other evaluator stacks are disjoint from the compiler's stacks. -/
def liftEvaluator : CircuitEvalTM.Code → Code
  | .push k f q => .push (evalStack k) (fun r => cast (evalAlphabet k) (f r.evaluator)) (liftEvaluator q)
  | .peek k f q => .peek (evalStack k)
      (fun r b => { r with evaluator := f r.evaluator (b.map (cast (evalAlphabet k).symm)) }) (liftEvaluator q)
  | .pop k f q => .pop (evalStack k)
      (fun r b => { r with evaluator := f r.evaluator (b.map (cast (evalAlphabet k).symm)) }) (liftEvaluator q)
  | .load f q => .load (fun r => { r with evaluator := f r.evaluator }) (liftEvaluator q)
  | .branch f a b => .branch (fun r => f r.evaluator) (liftEvaluator a) (liftEvaluator b)
  | .goto f => .goto fun r => .evaluate (f r.evaluator)
  | .halt => .goto fun _ => .cleanupWires

def jump (l : Label) : Code := .load (fun _ => clear) (.goto fun _ => l)

def readBit (onFalse onTrue : Code) : Code :=
  .pop (.compiler .source) (fun r b => { r with bit := b })
    (.branch (fun r => r.bit == some false) onFalse
      (.branch (fun r => r.bit == some true) onTrue (.load (fun _ => clear) .halt)))

def loadInputBit (b : Bool) : Code :=
  .push (.compiler .scratch) (fun _ => ()) (.push .wires (fun _ => b) (jump .inputBits))

def instructions : Label → Code
  | .compile l => liftCompiler (FormulaCompilerTM.instructions l)
  | .evaluate l => liftEvaluator (CircuitEvalTM.instructions l)
  | .handoff => .branch (fun r => r.compiler.accepted) (.goto fun _ => .evaluate .dispatch) .halt
  | .inputWidth => readBit (jump .inputBits) (.push (.compiler .width) (fun _ => ()) (jump .inputWidth))
  | .inputBits =>
    .pop (.compiler .width) (fun r u => { r with present := u.isSome })
      (.branch (fun r => r.present) (readBit (loadInputBit false) (loadInputBit true)) (jump .restoreWidth))
  | .restoreWidth =>
    .pop (.compiler .scratch) (fun r u => { r with present := u.isSome })
      (.branch (fun r => r.present) (.push (.compiler .width) (fun _ => ()) (jump .restoreWidth))
        (.push (.compiler .pending) (fun _ => .finishCircuit)
          (.push (.compiler .pending) (fun _ => .readOutput) (jump (.compile .countGates)))))
  | .cleanupWires =>
    .pop .wires (fun r b => { r with present := b.isSome })
      (.branch (fun r => r.present) (jump .cleanupWires) (jump .cleanupWidth))
  | .cleanupWidth =>
    .pop (.compiler .width) (fun r u => { r with present := u.isSome })
      (.branch (fun r => r.present) (jump .cleanupWidth) (.load (fun _ => clear) .halt))

def machine : FinTM2 where
  K := Stack
  k₀ := .compiler .source
  k₁ := .results
  Γ := Alphabet
  Λ := Label
  main := .inputWidth
  σ := Register
  initialState := clear
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

abbrev Cfg := machine.Cfg

def result (suffix : List Bool) (value : Bool) : Cfg :=
  ⟨none, clear, fun k => match k with
    | .compiler .source => suffix
    | .results => [value]
    | _ => []⟩

def input {n : Nat} (x : Transcript n) (circuitBits : List Bool) : List Bool :=
  ThresholdEncoding.unary n ++ List.ofFn x ++ circuitBits

def timeBound {n : Nat} (C : BooleanCircuit n) (circuitLength : Nat) : Nat :=
  (3 * n + 3) + FormulaCompilerTM.circuitCompileBudget n circuitLength + 1 +
    CircuitEvalTM.circuitTime C + (2 * (n + C.gateCount) + 2)

end NPOracle.RawCircuitTM
