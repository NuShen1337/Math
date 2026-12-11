import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Tactic.DeriveFintype

namespace NPOracle.GridTiling.TilingEqualityFlagsTM

open Turing

inductive Half where
  | before | after
  deriving DecidableEq

instance : Fintype Half := Fintype.ofList [.before, .after] (by intro k; cases k <;> simp)

inductive Stack where
  | count (half : Half)
  | saved | rows | columns
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .count _ | .saved => Unit
  | .rows | .columns => Bool

inductive Label where
  | emit (half : Half) | restore (half : Half)
  deriving DecidableEq, Fintype

abbrev Code := TM2.Stmt Alphabet Label Bool
abbrev Cfg := TM2.Cfg Alphabet Label Bool

def jump (l : Label) : Code := .load (fun _ => false) (.goto fun _ => l)

def emit (bit : Bool) (tail : Code) : Code :=
  .push .rows (fun _ => bit) (.push .columns (fun _ => bit) tail)

def readUnit (k : Stack) (yes no : Code) : Code :=
  .pop k (fun _ x => x.isSome) (.branch id yes no)

def instructions : Label → Code
  | .emit half =>
    readUnit (.count half) (.push .saved (fun _ => ()) (emit false (jump (.emit half))))
      (jump (.restore half))
  | .restore half =>
    readUnit .saved (.push (.count half) (fun _ => ()) (jump (.restore half)))
      (match half with
      | .after => emit true (jump (.emit .before))
      | .before => .load (fun _ => false) .halt)

def machine : FinTM2 where
  K := Stack
  k₀ := .count .before
  k₁ := .rows
  Γ := Alphabet
  Λ := Label
  main := .emit .after
  σ := Bool
  initialState := false
  Γk₀Fin := inferInstanceAs (Fintype Unit)
  m := instructions

structure Tapes where
  count : Half → List Unit := fun _ => []
  saved : List Unit := []
  rows : List Bool := []
  columns : List Bool := []

def config (l : Option Label) (s : Tapes) : Cfg :=
  ⟨l, false, fun
    | .count half => s.count half
    | .saved => s.saved
    | .rows => s.rows
    | .columns => s.columns⟩

def ready (l : Label) (s : Tapes) : Cfg := config (some l) s

def counts (before after : Nat) : Half → List Unit
  | .before => List.replicate before ()
  | .after => List.replicate after ()

def flags (before after : Nat) : List Bool := List.replicate before false ++ true :: List.replicate after false

def start (before after : Nat) : Cfg := ready (.emit .after) { count := counts before after }

def final (before after : Nat) : Cfg :=
  config none { count := counts before after, rows := flags before after, columns := flags before after }

def timeBound (before after : Nat) : Nat := 2 * (before + after + 2)

end NPOracle.GridTiling.TilingEqualityFlagsTM
