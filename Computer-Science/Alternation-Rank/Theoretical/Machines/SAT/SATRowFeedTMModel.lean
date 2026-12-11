import Mathlib.Computability.TuringMachine.Computable

namespace NPOracle.SATRowFeedTM

open Turing

inductive Stack where
  | copies | coins | answers | coinWidth | answerWidth | scratch | random | trace | past
  deriving DecidableEq

instance : Fintype Stack := Fintype.ofList
  [.copies, .coins, .answers, .coinWidth, .answerWidth, .scratch, .random, .trace, .past]
  (by intro k; cases k <;> simp)

abbrev Alphabet : Stack → Type
  | .copies | .coinWidth | .answerWidth => Unit
  | _ => Bool

inductive Label where
  | next | loadCoins | restoreCoins | loadTrace | restoreTrace | clearCoins | clearPast
  deriving DecidableEq

instance : Fintype Label := Fintype.ofList
  [.next, .loadCoins, .restoreCoins, .loadTrace, .restoreTrace, .clearCoins, .clearPast]
  (by intro l; cases l <;> simp)

abbrev Cfg := TM2.Cfg Alphabet Label (Option Bool)
abbrev Code := TM2.Stmt Alphabet Label (Option Bool)

def jump (l : Label) : Code := .load (fun _ => none) (.goto fun _ => l)
def finish (ready : Bool) : Code := .load (fun _ => some ready) .halt

/-- Each repetition consumes one count marker even if both of its fields
are empty. After the verifier returns, its two saved words have the exact
lengths needed to rebuild the counters for the next repetition. -/
def instructions : Label → Code
  | .next => .pop .copies (fun _ u => some u.isSome) (.branch (· == some true) (jump .loadCoins) (finish false))
  | .loadCoins => .pop .coinWidth (fun _ u => some u.isSome)
      (.branch (· == some true)
        (.pop .coins (fun _ b => b) (.branch Option.isSome
          (.push .scratch (·.getD false) (jump .loadCoins)) (finish false))) (jump .restoreCoins))
  | .restoreCoins => .pop .scratch (fun _ b => b) (.branch Option.isSome
      (.push .random (·.getD false) (jump .restoreCoins)) (jump .loadTrace))
  | .loadTrace => .pop .answerWidth (fun _ u => some u.isSome)
      (.branch (· == some true)
        (.pop .answers (fun _ b => b) (.branch Option.isSome
          (.push .scratch (·.getD false) (jump .loadTrace)) (finish false))) (jump .restoreTrace))
  | .restoreTrace => .pop .scratch (fun _ b => b) (.branch Option.isSome
      (.push .trace (·.getD false) (jump .restoreTrace)) (finish true))
  | .clearCoins => .pop .random (fun _ b => b) (.branch Option.isSome
      (.push .coinWidth (fun _ => ()) (jump .clearCoins)) (jump .clearPast))
  | .clearPast => .pop .past (fun _ b => b) (.branch Option.isSome
      (.push .answerWidth (fun _ => ()) (jump .clearPast)) (jump .next))

def machine : FinTM2 where
  K := Stack
  Γ := Alphabet
  Λ := Label
  σ := Option Bool
  k₀ := .coins
  k₁ := .trace
  main := .next
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

structure Tapes where
  copies : List Unit := []
  coins : List Bool := []
  answers : List Bool := []
  coinWidth : List Unit := []
  answerWidth : List Unit := []
  scratch : List Bool := []
  random : List Bool := []
  trace : List Bool := []
  past : List Bool := []

def config (l : Option Label) (value : Option Bool) (t : Tapes) : Cfg := ⟨l, value, fun
  | .copies => t.copies
  | .coins => t.coins
  | .answers => t.answers
  | .coinWidth => t.coinWidth
  | .answerWidth => t.answerWidth
  | .scratch => t.scratch
  | .random => t.random
  | .trace => t.trace
  | .past => t.past⟩

def ready (l : Label) (t : Tapes) : Cfg := config (some l) none t

def stream (coins answers : List Bool) (copies coinWidth answerWidth : Nat) : Tapes :=
  { copies := List.replicate copies (), coins := coins, answers := answers,
    coinWidth := List.replicate coinWidth (), answerWidth := List.replicate answerWidth () }

def start (coins answers : List Bool) (copies coinWidth answerWidth : Nat) : Cfg :=
  ready .next (stream coins answers copies coinWidth answerWidth)

def loaded (coins answers random trace : List Bool) (copies : Nat) : Cfg :=
  config none (some true)
    { copies := List.replicate copies (), coins := coins, answers := answers,
      random := random, trace := trace }

def cleanup (coins answers random trace : List Bool) (copies : Nat) : Cfg :=
  ready .clearCoins
    { copies := List.replicate copies (), coins := coins, answers := answers,
      random := random, past := trace.reverse }

def loadTime (coins calls : Nat) := 2 * coins + 2 * calls + 5
def clearTime (coins calls : Nat) := coins + calls + 2

end NPOracle.SATRowFeedTM
