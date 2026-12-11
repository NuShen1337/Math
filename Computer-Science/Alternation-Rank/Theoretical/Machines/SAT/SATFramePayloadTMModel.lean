import Mathlib.Computability.TuringMachine.Computable

namespace NPOracle.SATFramePayloadTM

open Turing

inductive Stack where
  | source | count | reversed | payload
  deriving DecidableEq

instance : Fintype Stack := Fintype.ofList [.source, .count, .reversed, .payload] (by
  intro tape
  cases tape <;> simp)

inductive Label where
  | take | restore
  deriving DecidableEq

instance : Fintype Label := Fintype.ofList [.take, .restore] (by intro label; cases label <;> simp)

abbrev Alphabet := fun _ : Stack => Bool
abbrev Code := TM2.Stmt Alphabet Label (Option Bool)
abbrev Cfg := TM2.Cfg Alphabet Label (Option Bool)

def jump (label : Label) : Code := .load (fun _ => none) (.goto fun _ => label)

def instructions : Label → Code
  | .take => .pop .count (fun _ token => token) (.branch (· == some true)
      (.pop .source (fun _ token => token) (.branch Option.isSome
        (.push .reversed (Option.getD · false) (jump .take)) (.load (fun _ => some false) .halt)))
      (jump .restore))
  | .restore => .pop .reversed (fun _ token => token) (.branch Option.isSome
      (.push .payload (Option.getD · false) (jump .restore)) (.load (fun _ => some true) .halt))

/-- Consume one count marker and one payload bit per step, preserving the
unread suffix. The restore phase transfers the payload in its original order. -/
def machine : FinTM2 where
  K := Stack
  k₀ := .source
  k₁ := .payload
  Γ := Alphabet
  Λ := Label
  main := .take
  σ := Option Bool
  initialState := none
  m := instructions

def config (label : Option Label) (source count reversed payload : List Bool) : Cfg :=
  ⟨label, none, fun
    | .source => source
    | .count => count
    | .reversed => reversed
    | .payload => payload⟩

def final (suffix payload : List Bool) : Cfg := {config none suffix [] [] payload with var := some true}

end NPOracle.SATFramePayloadTM
