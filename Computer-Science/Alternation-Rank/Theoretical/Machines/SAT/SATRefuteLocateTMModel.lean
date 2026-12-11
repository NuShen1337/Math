import Mathlib.Computability.TuringMachine.Computable

namespace NPOracle.SATRefuteLocateTM

open Turing

inductive Stack where
  | coins | answers | index | coinWidth | calls | scratch | reversed | history | random
  deriving DecidableEq

instance : Fintype Stack := Fintype.ofList
  [.coins, .answers, .index, .coinWidth, .calls, .scratch, .reversed, .history, .random]
  (by intro k; cases k <;> simp)

abbrev Alphabet : Stack → Type
  | .index | .coinWidth | .calls | .scratch => Unit
  | _ => Bool

inductive Label where
  | locate | skipCoins | restoreWidth | reset | history | take | restore
  deriving DecidableEq

instance : Fintype Label := Fintype.ofList [.locate, .skipCoins, .restoreWidth, .reset, .history, .take, .restore]
  (by intro l; cases l <;> simp)

abbrev Cfg := TM2.Cfg Alphabet Label (Option Bool)
abbrev Code := TM2.Stmt Alphabet Label (Option Bool)

def jump (l : Label) : Code := .load (fun _ => none) (.goto fun _ => l)
def marker (_ : Option Bool) (u : Option Unit) : Option Bool := some u.isSome
def reject : Code := .load (fun _ => none) .halt

/-- Decrement the global index as answer bits pass. A row boundary
discards its history and one coin tape, restoring both width counters.
The selected answer stays on its stack while its two inputs are read. -/
def instructions : Label → Code
  | .locate => .pop .calls marker
      (.branch (· == some true)
        (.pop .index marker (.branch (· == some true)
          (.pop .answers (fun _ b => b) (.branch Option.isSome
            (.push .reversed (·.getD false) (jump .locate)) reject))
          (jump .history))) (jump .skipCoins))
  | .skipCoins => .pop .coinWidth marker
      (.branch (· == some true)
        (.pop .coins (fun _ b => b) (.branch Option.isSome
          (.push .scratch (fun _ => ()) (jump .skipCoins)) reject)) (jump .restoreWidth))
  | .restoreWidth => .pop .scratch marker (.branch (· == some true)
      (.push .coinWidth (fun _ => ()) (jump .restoreWidth)) (jump .reset))
  | .reset => .pop .reversed (fun _ b => b) (.branch Option.isSome
      (.push .calls (fun _ => ()) (jump .reset)) (jump .locate))
  | .history => .pop .reversed (fun _ b => b) (.branch Option.isSome
      (.push .history (·.getD false) (jump .history)) (jump .take))
  | .take => .pop .coinWidth marker
      (.branch (· == some true)
        (.pop .coins (fun _ b => b) (.branch Option.isSome
          (.push .reversed (·.getD false) (jump .take)) reject)) (jump .restore))
  | .restore => .pop .reversed (fun _ b => b) (.branch Option.isSome
      (.push .random (·.getD false) (jump .restore)) (.pop .answers (fun _ b => b) .halt))

def machine : FinTM2 where
  K := Stack
  Γ := Alphabet
  Λ := Label
  σ := Option Bool
  k₀ := .answers
  k₁ := .history
  main := .locate
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

structure Tapes where
  coins : List Bool := []
  answers : List Bool := []
  index : List Unit := []
  coinWidth : List Unit := []
  calls : List Unit := []
  scratch : List Unit := []
  reversed : List Bool := []
  history : List Bool := []
  random : List Bool := []

def config (l : Option Label) (v : Option Bool) (t : Tapes) : Cfg := ⟨l, v, fun
  | .coins => t.coins
  | .answers => t.answers
  | .index => t.index
  | .coinWidth => t.coinWidth
  | .calls => t.calls
  | .scratch => t.scratch
  | .reversed => t.reversed
  | .history => t.history
  | .random => t.random⟩

def ready (l : Label) (t : Tapes) := config (some l) none t

def start (coins answers : List Bool) (coinWidth calls index : Nat) : Cfg :=
  ready .locate
    { coins := coins, answers := answers, coinWidth := List.replicate coinWidth (),
      calls := List.replicate calls (), index := List.replicate index () }

def final (coins answers random before : List Bool) (left : Nat) (claim : Bool) : Cfg :=
  config none (some claim)
    { coins := coins, answers := answers, random := random, history := before, calls := List.replicate left () }

def rowTime (coins calls : Nat) := 2 * coins + 2 * calls + 4
def timeBound (copies coins calls : Nat) := copies * rowTime coins calls

end NPOracle.SATRefuteLocateTM
