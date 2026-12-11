import Theoretical.Machines.SAT.RawSATBatchModel
import Theoretical.Machines.BitOracle.BitOracleTimeModel

namespace NPOracle.RawSATBatchOracleTM

open Turing

inductive Stack where
  | source | remaining | length | scratch | query | replies | answer
  deriving DecidableEq

instance : Fintype Stack := Fintype.ofList [.source, .remaining, .length, .scratch, .query, .replies, .answer] (by
  intro s
  cases s <;> simp)

inductive Label where
  | header | next | length | extract | restore | ask | clearQuery | reverseReplies
  deriving DecidableEq

instance : Fintype Label := Fintype.ofList [.header, .next, .length, .extract, .restore, .ask, .clearQuery, .reverseReplies] (by
  intro label
  cases label <;> simp)

abbrev Alphabet := fun _ : Stack => Bool
abbrev Code := TM2.Stmt Alphabet Label (Option Bool)
abbrev Cfg := TM2.Cfg Alphabet Label (Option Bool)

def jump (label : Label) : Code := .load (fun _ => none) (.goto fun _ => label)

def pop (tape : Stack) (next : Code) : Code := .pop tape (fun _ tok => tok) next

def readUnaryInto (tape : Stack) (read finish : Label) : Code :=
  pop .source (.branch (· == some true) (.push tape (fun _ => true) (jump read))
    (.branch (· == some false) (jump finish) .halt))

def instructions : Label → Code
  | .header => readUnaryInto .remaining .header .next
  | .next => pop .remaining (.branch Option.isSome (jump .length)
      (.peek .source (fun _ tok => tok) (.branch Option.isNone (jump .reverseReplies) .halt)))
  | .length => readUnaryInto .length .length .extract
  | .extract => pop .length (.branch Option.isSome
      (pop .source (.branch Option.isSome (.push .scratch (Option.getD · false) (jump .extract)) .halt))
      (jump .restore))
  | .restore => pop .scratch (.branch Option.isSome (.push .query (Option.getD · false) (jump .restore)) (jump .ask))
  | .ask => .halt
  | .clearQuery => pop .query (.branch Option.isSome (jump .clearQuery) (jump .next))
  | .reverseReplies => pop .replies (.branch Option.isSome (.push .answer (Option.getD · false) (jump .reverseReplies))
      (.load (fun _ => none) .halt))

def base : FinTM2 where
  K := Stack
  k₀ := .source
  k₁ := .answer
  Γ := Alphabet
  Λ := Label
  main := .header
  σ := Option Bool
  initialState := none
  m := instructions

/-- The sole oracle instruction reads the actual query stack. It appends
the reply and enters ordinary TM₂ code that clears that stack. -/
def machine : BitOracleTime.Machine where
  base := base
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  queryStack := .query
  queryAlphabet := Equiv.refl Bool
  calls label := decide ((show Label from label) = Label.ask)
  resume _ reply := .push .replies (fun _ => reply) (jump .clearQuery)

abbrev RunsIn (oracle : List Bool → Bool) (initial final : Cfg) (time : Nat) : Prop :=
  Nonempty (StateTransition.EvalsToInTime (machine.step oracle) initial (some final) time)

structure Tapes where
  source : List Bool := []
  remaining : List Bool := []
  length : List Bool := []
  scratch : List Bool := []
  query : List Bool := []
  replies : List Bool := []
  answer : List Bool := []

def config (label : Option Label) (tapes : Tapes) : Cfg :=
  ⟨label, none, fun
    | .source => tapes.source
    | .remaining => tapes.remaining
    | .length => tapes.length
    | .scratch => tapes.scratch
    | .query => tapes.query
    | .replies => tapes.replies
    | .answer => tapes.answer⟩

def blockClock : List (List Bool) → Nat
  | [] => 0
  | head :: tail => 4 * head.length + 6 + blockClock tail

def frameClock (words : List (List Bool)) : Nat := words.length + 1 + blockClock words + 1 + (words.length + 1)

end NPOracle.RawSATBatchOracleTM
