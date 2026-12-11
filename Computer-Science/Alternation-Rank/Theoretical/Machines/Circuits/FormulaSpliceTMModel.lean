import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Tactic.DeriveFintype

namespace NPOracle.FormulaSpliceTM

open Turing

inductive Field where
  | first | second | third
  deriving DecidableEq

instance : Fintype Field := Fintype.ofList [.first, .second, .third] (by intro k; cases k <;> simp)

inductive Piece where
  | literal (bit : Bool)
  | copy (field : Field)
  deriving DecidableEq, Fintype

inductive Stack where
  | pattern | argument (field : Field) | saved | reversed | output
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .pattern => Piece
  | _ => Bool

inductive Label where
  | read | field (f : Field) | restore (f : Field) | finish
  deriving DecidableEq, Fintype

abbrev Register := Option Piece
abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register

def jump (l : Label) : Code := .load (fun _ => none) (.goto fun _ => l)

def readBit (k : Stack) (h : Alphabet k = Bool) (yes no : Code) : Code :=
  .pop k (fun _ x => x.map (fun b => .literal (cast h b))) (.branch Option.isSome yes no)

def savedBit : Register → Bool
  | some (.literal b) => b
  | _ => false

def literalPiece : Register → Bool
  | some (.literal _) => true
  | _ => false

def isCopy (f : Field) : Register → Bool
  | some (.copy g) => decide (g = f)
  | _ => false

def instructions : Label → Code
  | .read =>
    .pop .pattern (fun _ x => x) (.branch literalPiece
      (.push .reversed savedBit (jump .read))
      (.branch (isCopy .first) (jump (.field .first))
        (.branch (isCopy .second) (jump (.field .second))
          (.branch (isCopy .third) (jump (.field .third)) (jump .finish)))))
  | .field f =>
    readBit (.argument f) rfl (.push .saved savedBit (.push .reversed savedBit (jump (.field f))))
      (jump (.restore f))
  | .restore f =>
    readBit .saved rfl (.push (.argument f) savedBit (jump (.restore f))) (jump .read)
  | .finish =>
    readBit .reversed rfl (.push .output savedBit (jump .finish)) (.load (fun _ => none) .halt)

def machine : FinTM2 where
  K := Stack
  k₀ := .pattern
  k₁ := .output
  Γ := Alphabet
  Λ := Label
  main := .read
  σ := Register
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Piece)
  m := instructions

structure Tapes where
  pattern : List Piece := []
  argument : Field → List Bool := fun _ => []
  saved : List Bool := []
  reversed : List Bool := []
  output : List Bool := []

def config (l : Option Label) (s : Tapes) : Cfg :=
  ⟨l, none, fun
    | .pattern => s.pattern
    | .argument f => s.argument f
    | .saved => s.saved
    | .reversed => s.reversed
    | .output => s.output⟩

def ready (l : Label) (s : Tapes) : Cfg := config (some l) s

def Piece.expand (args : Field → List Bool) : Piece → List Bool
  | .literal b => [b]
  | .copy f => args f

def expand (args : Field → List Bool) (pattern : List Piece) : List Bool :=
  pattern.flatMap (Piece.expand args)

def start (args : Field → List Bool) (pattern : List Piece) : Cfg := ready .read { pattern, argument := args }

def final (args : Field → List Bool) (pattern : List Piece) : Cfg :=
  config none { argument := args, output := expand args pattern }

def timeBound (args : Field → List Bool) (pattern : List Piece) : Nat :=
  3 * (pattern.length + (expand args pattern).length) + 2

end NPOracle.FormulaSpliceTM
