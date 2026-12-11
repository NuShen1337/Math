import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Tactic.DeriveFintype

namespace NPOracle.UnaryProductTM

open Turing

inductive Slot where
  | count | base | scratch | output
  deriving DecidableEq

instance : Fintype Slot := Fintype.ofList [.count, .base, .scratch, .output] (by intro k; cases k <;> simp)

inductive Label where
  | next | save | restore
  deriving DecidableEq

instance : Fintype Label := Fintype.ofList [.next, .save, .restore] (by intro l; cases l <;> simp)

abbrev Alphabet := fun _ : Slot => Bool
abbrev Code := TM2.Stmt Alphabet Label Bool
abbrev Cfg := TM2.Cfg Alphabet Label Bool

def jump (l : Label) : Code := .load (fun _ => false) (.goto fun _ => l)

def pop (k : Slot) (present empty : Code) : Code := .pop k (fun _ b => b.isSome) (.branch id present empty)

/-- For each counter cell, make one pass over the base, restoring it while
writing one unary cell per symbol onto the result stack. -/
def instructions : Label → Code
  | .next => pop .count (jump .save) (.load (fun _ => false) .halt)
  | .save => pop .base (.push .scratch (fun _ => true) (jump .save)) (jump .restore)
  | .restore => pop .scratch (.push .base (fun _ => true) (.push .output (fun _ => true) (jump .restore))) (jump .next)

def machine : FinTM2 where
  K := Slot
  k₀ := .count
  k₁ := .output
  Γ := Alphabet
  Λ := Label
  main := .next
  σ := Bool
  initialState := false
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

def cells (n : Nat) : List Bool := List.replicate n true

def config (l : Option Label) (count base scratch : Nat) (output : List Bool) : Cfg :=
  ⟨l, false, fun | .count => cells count | .base => cells base | .scratch => cells scratch | .output => output⟩

end NPOracle.UnaryProductTM
