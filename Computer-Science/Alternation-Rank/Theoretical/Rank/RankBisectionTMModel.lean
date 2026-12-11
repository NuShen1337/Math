import Theoretical.Rank.RankThresholdSearchModel
import Mathlib.Computability.TuringMachine.Computable

namespace NPOracle.RankBisectionTM

open Turing

inductive Field where
  | pending | selected | header
  deriving DecidableEq

inductive Stack where
  | source (f : Field) | saved | query | output
  deriving DecidableEq

instance : Fintype Stack :=
  Fintype.ofList [.source .pending, .source .selected, .source .header, .saved, .query, .output]
    (by intro k; cases k with | source f => cases f <;> simp | _ => simp)

inductive Label where
  | beginRound | copy (f : Field) | restore (f : Field) | ask | drain | finish
  deriving DecidableEq

instance : Fintype Label :=
  Fintype.ofList [.beginRound, .copy .pending, .copy .selected, .copy .header,
    .restore .pending, .restore .selected, .restore .header, .ask, .drain, .finish]
    (by intro k; cases k with | copy f | restore f => cases f <;> simp | _ => simp)

abbrev Alphabet (_ : Stack) := Bool
abbrev Cfg := TM2.Cfg Alphabet Label (Option Bool)
abbrev Code := TM2.Stmt Alphabet Label (Option Bool)

def jump (l : Label) : Code := .load (fun _ => none) (.goto fun _ => l)

def Field.afterCopy : Field → Code
  | .pending => .push .query (fun _ => true) (jump (.copy .selected))
  | .selected => jump (.copy .header)
  | .header => jump .ask

def instructions : Label → Code
  | .beginRound =>
    .pop (.source .pending) (fun _ b => b)
      (.branch Option.isSome (jump (.copy .pending)) (jump .finish))
  | .copy f =>
    .pop (.source f) (fun _ b => b)
      (.branch Option.isSome
        (.push .saved (Option.getD · false) (.push .query (Option.getD · false) (jump (.copy f))))
        (jump (.restore f)))
  | .restore f =>
    .pop .saved (fun _ b => b)
      (.branch Option.isSome (.push (.source f) (Option.getD · false) (jump (.restore f))) f.afterCopy)
  | .ask => .halt
  | .drain =>
    .pop .query (fun _ b => b) (.branch Option.isSome (jump .drain) (jump .beginRound))
  | .finish =>
    .pop (.source .selected) (fun _ b => b)
      (.branch Option.isSome (.push .output (Option.getD · false) (jump .finish)) .halt)

def machine : FinTM2 where
  K := Stack
  k₀ := .source .header
  k₁ := .output
  Γ := Alphabet
  Λ := Label
  main := .beginRound
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

/-- The finite machine has a designated oracle state. It issues the word
already on the query stack and stores the single Boolean reply. -/
def step (answer : List Bool → Bool) (c : Cfg) : Option Cfg :=
  match c.l with
  | some .ask => some ⟨some .drain, none,
      Function.update c.stk (.source .selected) (answer (c.stk .query) :: c.stk (.source .selected))⟩
  | _ => machine.step c

structure Tapes where
  fields : Field → List Bool := fun _ => []
  saved : List Bool := []
  query : List Bool := []
  output : List Bool := []

def put (s : Tapes) (f : Field) (bits : List Bool) : Tapes :=
  { s with fields := Function.update s.fields f bits }

def config (l : Option Label) (s : Tapes) : Cfg :=
  ⟨l, none, fun k => match k with
    | .source f => s.fields f
    | .saved => s.saved
    | .query => s.query
    | .output => s.output⟩

def ready (l : Label) (s : Tapes) : Cfg := config (some l) s

def inputTapes (header selected : List Bool) (remaining : Nat) : Tapes :=
  { fields := fun f => match f with
      | .header => header.reverse
      | .selected => selected
      | .pending => List.replicate remaining false }

def start (header : List Bool) (width : Nat) : Cfg :=
  ready .beginRound (inputTapes header [] width)

def trialWord (header selected : List Bool) (remaining : Nat) : List Bool :=
  header ++ selected.reverse ++ true :: List.replicate remaining false

def searchBits (answer : List Bool → Bool) (header chosen : List Bool) : Nat → List Bool
  | 0 => chosen.reverse
  | n + 1 => searchBits answer header (answer (trialWord header chosen n) :: chosen) n

def final (header output : List Bool) : Cfg :=
  config none { fields := fun f => match f with | .header => header.reverse | _ => [], output }

def timeBound (header chosen : List Bool) (remaining : Nat) : Nat :=
  12 * (remaining + 1) * (header.length + chosen.length + remaining + 2)

end NPOracle.RankBisectionTM
