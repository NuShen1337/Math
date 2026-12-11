import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Tactic.DeriveFintype

namespace NPOracle.StackCopyTM

open Turing StateTransition

inductive Stack where
  | source | scratch | target
  deriving DecidableEq

instance : Fintype Stack := Fintype.ofList [.source, .scratch, .target] (by intro k; cases k <;> simp)

inductive Label where
  | save | copy
  deriving DecidableEq

instance : Fintype Label := Fintype.ofList [.save, .copy] (by intro l; cases l <;> simp)

abbrev Alphabet (α : Type) := fun _ : Stack => α
abbrev Code (α : Type) := TM2.Stmt (Alphabet α) Label (Option α)
abbrev Cfg (α : Type) := TM2.Cfg (Alphabet α) Label (Option α)

variable {α : Type}

def jump (l : Label) : Code α := .load (fun _ => none) (.goto fun _ => l)

def instructions [Inhabited α] : Label → Code α
  | .save =>
    .pop .source (fun _ x => x) (.branch Option.isSome
      (.push .scratch (Option.getD · default) (jump .save))
      (jump .copy))
  | .copy =>
    .pop .scratch (fun _ x => x) (.branch Option.isSome
      (.push .source (Option.getD · default) (.push .target (Option.getD · default) (jump .copy))) .halt)

def machine [Fintype α] [Inhabited α] : FinTM2 where
  K := Stack
  k₀ := .source
  k₁ := .target
  Γ := Alphabet α
  Λ := Label
  main := .save
  σ := Option α
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype α)
  m := instructions

def config (l : Option Label) (src scratch dst : List α) : Cfg α :=
  ⟨l, none, fun | .source => src | .scratch => scratch | .target => dst⟩

def start (src dst : List α) : Cfg α := config (some .save) src [] dst

def final (src dst : List α) : Cfg α := config none src [] (src ++ dst)

end NPOracle.StackCopyTM
