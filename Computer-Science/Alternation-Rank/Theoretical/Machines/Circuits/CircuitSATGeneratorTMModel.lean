import Theoretical.Machines.Circuits.RawCircuitTMModel
import Theoretical.Machines.Core.StackPhaseLink

namespace NPOracle.CircuitSATGeneratorTM

open Turing ThresholdEncoding

/-- A SAT query starts with its variable count, followed by the ordinary
formula encoding. The entire formula must be consumed by the decoder. -/
def SAT (word : List Bool) : Prop :=
  ∃ n body, readUnary word = some (n, body) ∧
    ∃ p : UnboundedFormula (Fin n), readFormula n body.length body = some (p, []) ∧
      ∃ x : Transcript n, p.eval x = true

def literalQuery (answer : Bool) : List Bool :=
  unary 0 ++ encodeFormula (.literal answer : UnboundedFormula (Fin 0))

def query {n : Nat} (C : BooleanCircuit n) (history : Transcript n) : List Bool :=
  literalQuery (C.eval history)

inductive Label where
  | evaluate (l : RawCircuitTM.Label) | emit
  deriving DecidableEq, Fintype

abbrev Stack := RawCircuitTM.Stack
abbrev Alphabet := RawCircuitTM.Alphabet
abbrev Register := RawCircuitTM.Register
abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register

def evaluation : StackPhaseLink.Phase Alphabet RawCircuitTM.Label Register Alphabet Label Register where
  slot := id
  alphabet _ := rfl
  load := id
  save := id
  label := .evaluate
  stop := .emit

def instructions : Label → Code
  | .evaluate l => StackPhaseLink.code evaluation (RawCircuitTM.instructions l)
  | .emit => .push .results (fun _ => false) (.push .results (fun _ => false) (.push .results (fun _ => false) .halt))

def machine : FinTM2 where
  K := Stack
  k₀ := .compiler .source
  k₁ := .results
  Γ := Alphabet
  Λ := Label
  main := .evaluate .inputWidth
  σ := Register
  initialState := RawCircuitTM.clear
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

def timeBound (length : Nat) : Nat := 32*(length+1)^2+1

def generatedSystem (I : ActualRankEncoding.Instance) : System I.queries :=
  fun i h => SAT (query (I.localCircuit i) h)

end NPOracle.CircuitSATGeneratorTM
