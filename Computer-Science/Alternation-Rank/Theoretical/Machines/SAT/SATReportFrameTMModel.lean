import Theoretical.Machines.SAT.SATQueryCertificateModel

namespace NPOracle.SATReportFrameTM

open Turing

inductive Stack where
  | word | coins | answers | coinWidth | calls | reversed | innerWidth | outerWidth | code
  deriving DecidableEq

instance : Fintype Stack := Fintype.ofList
  [.word, .coins, .answers, .coinWidth, .calls, .reversed, .innerWidth, .outerWidth, .code]
  (by intro k; cases k <;> simp)

abbrev Alphabet : Stack → Type
  | .coinWidth | .calls | .innerWidth | .outerWidth => Unit
  | _ => Bool

inductive Label where
  | readTrace | writeTrace | readCoins | writeCoins | readWord | writeWord | inner | outer
  deriving DecidableEq

instance : Fintype Label := Fintype.ofList
  [.readTrace, .writeTrace, .readCoins, .writeCoins, .readWord, .writeWord, .inner, .outer]
  (by intro l; cases l <;> simp)

abbrev Cfg := TM2.Cfg Alphabet Label (Option Bool)
abbrev Code := TM2.Stmt Alphabet Label (Option Bool)

def jump (l : Label) : Code := .load (fun _ => none) (.goto fun _ => l)
def marker (_ : Option Bool) (u : Option Unit) : Option Bool := some u.isSome
def stop : Code := .load (fun _ => none) .halt

/-- Assemble the nested query frame from its last field backwards.
Restore the word and the two width counters while writing the code. -/
def instructions : Label → Code
  | .readTrace => .pop .calls marker (.branch (· == some true)
      (.pop .answers (fun _ b => b) (.branch Option.isSome
        (.push .reversed (·.getD false) (jump .readTrace)) stop)) (jump .writeTrace))
  | .writeTrace => .pop .reversed (fun _ b => b) (.branch Option.isSome
      (.push .code (·.getD false) (.push .calls (fun _ => ()) (jump .writeTrace))) (jump .readCoins))
  | .readCoins => .pop .coinWidth marker (.branch (· == some true)
      (.pop .coins (fun _ b => b) (.branch Option.isSome
        (.push .reversed (·.getD false) (jump .readCoins)) stop)) (jump .writeCoins))
  | .writeCoins => .pop .reversed (fun _ b => b) (.branch Option.isSome
      (.push .code (·.getD false) (.push .coinWidth (fun _ => ())
        (.push .outerWidth (fun _ => ()) (jump .writeCoins)))) (jump .readWord))
  | .readWord => .pop .word (fun _ b => b) (.branch Option.isSome
      (.push .reversed (·.getD false) (jump .readWord)) (jump .writeWord))
  | .writeWord => .pop .reversed (fun _ b => b) (.branch Option.isSome
      (.push .word (·.getD false) (.push .code (·.getD false)
        (.push .innerWidth (fun _ => ()) (.push .outerWidth (fun _ => ()) (jump .writeWord)))))
      (.push .code (fun _ => false) (.push .outerWidth (fun _ => ()) (jump .inner))))
  | .inner => .pop .innerWidth marker (.branch (· == some true)
      (.push .code (fun _ => true) (.push .outerWidth (fun _ => ()) (jump .inner)))
      (.push .code (fun _ => false) (jump .outer)))
  | .outer => .pop .outerWidth marker (.branch (· == some true)
      (.push .code (fun _ => true) (jump .outer)) stop)

def machine : FinTM2 where
  K := Stack
  Γ := Alphabet
  Λ := Label
  σ := Option Bool
  k₀ := .word
  k₁ := .code
  main := .readTrace
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

structure Tapes where
  word : List Bool := []
  coins : List Bool := []
  answers : List Bool := []
  coinWidth : List Unit := []
  calls : List Unit := []
  reversed : List Bool := []
  innerWidth : List Unit := []
  outerWidth : List Unit := []
  code : List Bool := []

def config (l : Option Label) (t : Tapes) : Cfg := ⟨l, none, fun
  | .word => t.word
  | .coins => t.coins
  | .answers => t.answers
  | .coinWidth => t.coinWidth
  | .calls => t.calls
  | .reversed => t.reversed
  | .innerWidth => t.innerWidth
  | .outerWidth => t.outerWidth
  | .code => t.code⟩

def ready (l : Label) (t : Tapes) := config (some l) t

def stream (word coins answers : List Bool) (coinWidth calls : Nat) : Tapes :=
  { word := word, coins := coins, answers := answers,
    coinWidth := List.replicate coinWidth (), calls := List.replicate calls () }

def start (word coins answers : List Bool) (coinWidth calls : Nat) : Cfg :=
  ready .readTrace (stream word coins answers coinWidth calls)

def final (word coins answers code : List Bool) (coinWidth calls : Nat) : Cfg :=
  config none { stream word coins answers coinWidth calls with code := code }

def timeBound (word coins calls : Nat) := 5 * word + 3 * coins + 2 * calls + 9

end NPOracle.SATReportFrameTM
