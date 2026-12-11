import Theoretical.Hierarchy.Field.ResidueHistoryCompareTMModel
import Mathlib.Tactic.DeriveFintype

namespace NPOracle.HistoryProgramTM

open Turing CircuitEvalTM

inductive Piece where
  | literal (token : Token)
  | historyInput
  deriving DecidableEq, Fintype

inductive Stack where
  | pattern | history | saved | reversed | output
  deriving DecidableEq

instance : Fintype Stack := Fintype.ofList [.pattern, .history, .saved, .reversed, .output] (by intro k; cases k <;> simp)

inductive Label where
  | read | loadHistory | restoreHistory | finish
  deriving DecidableEq

instance : Fintype Label := Fintype.ofList [.read, .loadHistory, .restoreHistory, .finish] (by intro k; cases k <;> simp)

abbrev Alphabet : Stack → Type
  | .pattern => Piece
  | .history | .saved => Bool
  | .reversed | .output => Token

structure Register where
  piece : Option Piece := none
  bit : Option Bool := none
  token : Option Token := none
  deriving Fintype

abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register

def jump (l : Label) : Code := .load (fun _ => {}) (.goto fun _ => l)

def literalToken (r : Register) : Option Token :=
  match r.piece with
  | some (.literal token) => some token
  | _ => none

def instructions : Label → Code
  | .read => .pop .pattern (fun r p => { r with piece := p })
      (.branch (fun r => r.piece.isSome)
        (.branch (fun r => (literalToken r).isSome)
          (.push .reversed (fun r => (literalToken r).getD .zero) (jump .read))
          (jump .loadHistory))
        (jump .finish))
  | .loadHistory => .pop .history (fun r b => { r with bit := b })
      (.branch (fun r => r.bit.isSome)
        (.push .saved (fun r => r.bit.getD false)
          (.push .reversed (fun r => if r.bit.getD false then .one else .zero)
            (.push .reversed (fun _ => .save) (jump .loadHistory))))
        (jump .restoreHistory))
  | .restoreHistory => .pop .saved (fun r b => { r with bit := b })
      (.branch (fun r => r.bit.isSome)
        (.push .history (fun r => r.bit.getD false) (jump .restoreHistory)) (jump .read))
  | .finish => .pop .reversed (fun r token => { r with token := token })
      (.branch (fun r => r.token.isSome)
        (.push .output (fun r => r.token.getD .zero) (jump .finish)) (.load (fun _ => {}) .halt))

def machine : FinTM2 where
  K := Stack
  Λ := Label
  σ := Register
  Γ := Alphabet
  k₀ := .pattern
  k₁ := .output
  main := .read
  initialState := {}
  Γk₀Fin := inferInstanceAs (Fintype Piece)
  m := instructions

def config (l : Option Label) (pattern : List Piece) (history saved : List Bool) (reversed output : List Token) : Cfg :=
  ⟨l, {}, fun k => match k with
    | .pattern => pattern | .history => history | .saved => saved | .reversed => reversed | .output => output⟩

def start (pattern : List Piece) (history : List Bool) : Cfg := config (some .read) pattern history [] [] []

def final (history : List Bool) (output : List Token) : Cfg := config none [] history [] [] output

def expandPiece (history : List Bool) : Piece → List Token
  | .literal token => [token]
  | .historyInput => inputCode history

def expand (pattern : List Piece) (history : List Bool) : List Token := pattern.flatMap (expandPiece history)

def clock (pattern : List Piece) (history : List Bool) : Nat :=
  3 * pattern.length + 2 * (expand pattern history).length + 2

end NPOracle.HistoryProgramTM

namespace NPOracle.BinaryResidue

open HistoryProgramTM

/-- Immutable comparison code follows each use of the same runtime
history bits. No invocation includes precomputed comparison answers. -/
def historyProgramPattern {h : Nat} (length : Nat) (slots : List (QuerySlot h)) : List Piece :=
  slots.reverse.flatMap fun slot => match slot with
    | .fixed _ => []
    | .compare index expected =>
      let C := compareHistoryCircuit length index expected
      .historyInput :: (CircuitEvalTM.circuitCode C ++
        List.replicate (length * h + C.gateCount) CircuitEvalTM.Token.dropWire).map Piece.literal

end NPOracle.BinaryResidue
