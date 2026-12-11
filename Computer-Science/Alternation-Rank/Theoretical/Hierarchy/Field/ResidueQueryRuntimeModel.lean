import Theoretical.Machines.Core.HistoryProgramTMModel
import Theoretical.Hierarchy.Field.ResidueQueryMachineModel

namespace NPOracle.ResidueQueryRuntime

open Turing StackPhaseLink

inductive Stack where
  | prepare (k : HistoryProgramTM.Stack)
  | generate (k : ResidueQueryMachine.Stack)
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .prepare k => HistoryProgramTM.Alphabet k
  | .generate k => ResidueQueryMachine.Alphabet k

inductive Label where
  | prepare (l : HistoryProgramTM.Label)
  | generate (l : ResidueQueryMachine.Label)
  | afterPrepare | finish
  deriving DecidableEq, Fintype

inductive Register where
  | prepare (r : HistoryProgramTM.Register)
  | generate (r : ResidueQueryMachine.Register)
  deriving Fintype

abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Code := TM2.Stmt Alphabet Label Register

def prepareRegister : Register → HistoryProgramTM.Register
  | .prepare r => r
  | .generate _ => {}

def generateRegister : Register → ResidueQueryMachine.Register
  | .prepare _ => .evaluate CircuitEvalTM.clear
  | .generate r => r

def generateSlot : ResidueQueryMachine.Stack → Stack
  | .evaluate .program => .prepare .output
  | k => .generate k

def preparePhase : Phase HistoryProgramTM.Alphabet HistoryProgramTM.Label HistoryProgramTM.Register
    Alphabet Label Register where
  slot := .prepare
  alphabet _ := rfl
  load := prepareRegister
  save := .prepare
  label := .prepare
  stop := .afterPrepare

/-- The emitted invocation stream is already on the comparison evaluator's
program stack at the phase boundary. -/
def generatePhase : Phase ResidueQueryMachine.Alphabet ResidueQueryMachine.Label ResidueQueryMachine.Register
    Alphabet Label Register where
  slot := generateSlot
  alphabet k := by cases k with | evaluate k => cases k <;> rfl | fill _ => rfl
  load := generateRegister
  save := .generate
  label := .generate
  stop := .finish

def instructions : Label → Code
  | .prepare l => code preparePhase (HistoryProgramTM.instructions l)
  | .generate l => code generatePhase (ResidueQueryMachine.instructions l)
  | .afterPrepare =>
    .load (fun _ => .generate (.evaluate CircuitEvalTM.clear)) (.goto fun _ => .generate (.evaluate .dispatch))
  | .finish => .halt

def machine : FinTM2 where
  K := Stack
  Λ := Label
  σ := Register
  Γ := Alphabet
  k₀ := .prepare .history
  k₁ := .generate (.fill .output)
  main := .prepare .read
  initialState := .prepare {}
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

def buffers (pattern : List HistoryProgramTM.Piece) (bits : List Bool) (query : List QueryTemplateTM.Piece)
    (word : List Bool) : ∀ s : Stack, List (Alphabet s)
  | .prepare .pattern => pattern
  | .prepare .history => bits
  | .generate (.fill .template) => query
  | .generate (.fill .output) => word
  | _ => []

def start (pattern : List HistoryProgramTM.Piece) (bits : List Bool) (query : List QueryTemplateTM.Piece) : Cfg :=
  ⟨some (.prepare .read), .prepare {}, buffers pattern bits query []⟩

def final (bits word : List Bool) : Cfg := ⟨none, .generate (.fill { valid := true }), buffers [] bits [] word⟩

def clock (h length : Nat) (program : List HistoryProgramTM.Piece) (bits word : List Bool) : Nat :=
  HistoryProgramTM.clock program bits + 1 + ResidueQueryMachine.queryMachineClock h length word + 1

end NPOracle.ResidueQueryRuntime
