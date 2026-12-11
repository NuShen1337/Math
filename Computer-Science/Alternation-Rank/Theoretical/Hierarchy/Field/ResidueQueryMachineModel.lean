import Theoretical.Hierarchy.Field.ResidueHistoryCompareTMModel
import Theoretical.Machines.Core.StackPhaseLink

namespace NPOracle.ResidueQueryMachine

open Turing StackPhaseLink BinaryResidue

inductive Stack where
  | evaluate (k : CircuitEvalTM.Stack)
  | fill (k : QueryTemplateTM.Stack)
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .evaluate k => CircuitEvalTM.Alphabet k
  | .fill k => QueryTemplateTM.Alphabet k

inductive Label where
  | evaluate (l : CircuitEvalTM.Label)
  | fill (l : QueryTemplateTM.Label)
  | handoff | finish
  deriving DecidableEq, Fintype

inductive Register where
  | evaluate (r : CircuitEvalTM.Register)
  | fill (r : QueryTemplateTM.Register)
  deriving Fintype

abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Code := TM2.Stmt Alphabet Label Register

def evalRegister : Register → CircuitEvalTM.Register
  | .evaluate r => r
  | .fill _ => CircuitEvalTM.clear

def fillRegister : Register → QueryTemplateTM.Register
  | .evaluate _ => {}
  | .fill r => r

def fillSlot : QueryTemplateTM.Stack → Stack
  | .bits => .evaluate .results
  | k => .fill k

def evalPhase : Phase CircuitEvalTM.Alphabet CircuitEvalTM.Label CircuitEvalTM.Register Alphabet Label Register where
  slot := .evaluate
  alphabet _ := rfl
  load := evalRegister
  save := .evaluate
  label := .evaluate
  stop := .handoff

/-- The verifier's comparison output and the template machine's flags are
the same physical stack. -/
def fillPhase : Phase QueryTemplateTM.Alphabet QueryTemplateTM.Label QueryTemplateTM.Register Alphabet Label Register where
  slot := fillSlot
  alphabet k := by cases k <;> rfl
  load := fillRegister
  save := .fill
  label := .fill
  stop := .finish

def instructions : Label → Code
  | .evaluate l => code evalPhase (CircuitEvalTM.instructions l)
  | .fill l => code fillPhase (QueryTemplateTM.instructions l)
  | .handoff => .load (fun _ => .fill {}) (.goto fun _ => .fill .read)
  | .finish => .halt

def machine : FinTM2 where
  K := Stack
  Γ := Alphabet
  Λ := Label
  σ := Register
  k₀ := .evaluate .program
  k₁ := .fill .output
  main := .evaluate .dispatch
  initialState := .evaluate CircuitEvalTM.clear
  Γk₀Fin := inferInstanceAs (Fintype CircuitEvalTM.Token)
  m := instructions

def buffers (program : List CircuitEvalTM.Token) (flags : List Bool)
    (pattern : List QueryTemplateTM.Piece) (word : List Bool) : ∀ s : Stack, List (Alphabet s)
  | .evaluate .program => program
  | .evaluate .results => flags
  | .fill .template => pattern
  | .fill .output => word
  | _ => []

def start (program : List CircuitEvalTM.Token) (pattern : List QueryTemplateTM.Piece) : Cfg :=
  ⟨some (.evaluate .dispatch), .evaluate CircuitEvalTM.clear, buffers program [] pattern []⟩

def final (word : List Bool) : Cfg := ⟨none, .fill { valid := true }, buffers [] [] [] word⟩

def queryMachineClock (h length : Nat) (word : List Bool) : Nat :=
  (word.length * historyCompareClock h length + 1) + 1 + (2 * word.length + 2) + 1

end NPOracle.ResidueQueryMachine
