import Theoretical.Hierarchy.Advice.RawParityWitnessInputTMModel
import Theoretical.Hierarchy.Advice.RawParityWitnessTMModel

namespace NPOracle.RawParityWitnessVerifierTM

open Turing StackPhaseLink

inductive Stack where
  | prepare (k : RawParityWitnessInputTM.Stack)
  | evaluate (k : RawCircuitTM.Stack)
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .prepare k => RawParityWitnessInputTM.Alphabet k
  | .evaluate k => RawCircuitTM.Alphabet k

inductive Label where
  | prepare (l : RawParityWitnessInputTM.Label)
  | evaluate (l : RawCircuitTM.Label)
  | prepared | checked | padding
  deriving DecidableEq, Fintype

structure Register where
  prepare : RawParityWitnessInputTM.Register := {}
  evaluate : RawCircuitTM.Register := RawCircuitTM.clear
  bit : Option Bool := none
  answer : Bool := false
  deriving Fintype

abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Code := TM2.Stmt Alphabet Label Register

def preparePhase : Phase RawParityWitnessInputTM.Alphabet RawParityWitnessInputTM.Label
    RawParityWitnessInputTM.Register Alphabet Label Register where
  slot := .prepare
  alphabet _ := rfl
  load := Register.prepare
  save := fun r => { prepare := r }
  label := .prepare
  stop := .prepared

def evaluateSlot : RawCircuitTM.Stack → Stack
  | .compiler .source => .prepare .word
  | k => .evaluate k

def evaluatePhase : Phase RawCircuitTM.Alphabet RawCircuitTM.Label RawCircuitTM.Register Alphabet Label Register where
  slot := evaluateSlot
  alphabet k := by cases k with | compiler k => cases k <;> rfl | _ => rfl
  load := Register.evaluate
  save := fun r => { evaluate := r }
  label := .evaluate
  stop := .checked

def readResult : Code :=
  .peek (.evaluate .results) (fun r v => {r with bit := v})
    (.branch (fun r => r.bit.isSome)
      (.load (fun r => {answer := r.bit.getD false}) (.goto fun _ => .padding))
      (.push (.evaluate .results) (fun _ => false) .halt))

def emitResult : Code :=
  .pop (.evaluate .results) (fun r _ => r) (.push (.evaluate .results) Register.answer .halt)

def instructions : Label → Code
  | .prepare l => code preparePhase (RawParityWitnessInputTM.instructions l)
  | .evaluate l => code evaluatePhase (RawCircuitTM.instructions l)
  | .prepared =>
    .branch (fun r => r.prepare.valid)
      (.load (fun _ => {}) (.goto fun _ => .evaluate RawCircuitTM.machine.main))
      (.push (.evaluate .results) (fun _ => false) .halt)
  | .checked =>
    .peek (.prepare .word) (fun r b => {r with bit := b})
      (.branch (fun r => r.bit.isSome) (.load (fun _ => {}) emitResult) readResult)
  | .padding =>
    .pop (.prepare .witness) (fun r b => {r with bit := b})
      (.branch (fun r => r.bit.isSome)
        (.load (fun r => {answer := r.answer && !r.bit.getD false}) (.goto fun _ => .padding)) emitResult)

def machine : FinTM2 where
  K := Stack
  Γ := Alphabet
  Λ := Label
  σ := Register
  k₀ := .prepare .word
  k₁ := .evaluate .results
  main := .prepare .arity
  initialState := {}
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

def emptyStacks : ∀ k, List (Alphabet k) := fun _ => []

def start (word witness : List Bool) : Cfg :=
  ⟨some (.prepare .arity), {}, fun k => match k with
    | .prepare .word => word
    | .prepare .witness => witness
    | _ => []⟩

def timeBound (length : Nat) : Nat := 32 * (2 * length + 1) ^ 2 + 5 * length + 8

end NPOracle.RawParityWitnessVerifierTM
