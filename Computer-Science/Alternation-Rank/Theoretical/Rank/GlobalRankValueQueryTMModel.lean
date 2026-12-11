import Theoretical.Rank.ActualRankValueQueryTMModel
import Theoretical.Rank.GlobalRankExpandTMModel

namespace NPOracle.GlobalRankValueQueryTM

open Turing

noncomputable section

abbrev Stack := ActualRankValueQueryTM.Stack ⊕ GlobalRankExpandTM.Stack

abbrev Alphabet : Stack → Type
  | .inl k => ActualRankValueQueryTM.Alphabet k
  | .inr k => GlobalRankExpandTM.Alphabet k

abbrev threshold : Stack := .inl ActualRankValueQueryTM.threshold
abbrev result : Stack := .inl .answer
abbrev reply : Stack := .inl .reply

def garbage : List Stack := (Finset.univ.erase result).toList

inductive Label where
  | ask
  | expand (label : GlobalRankExpandTM.Label)
  | compileStart | compile (label : RankInstanceTM.Label)
  | compareStart | compare (label : RawNatCompareTM.Label)
  | record | erase (slot : StackClearTM.Label garbage) | finish
  deriving DecidableEq, Fintype

structure Register where
  expand : GlobalRankExpandTM.Register := GlobalRankExpandTM.clear
  compiler : RankInstanceTM.Register := RankInstanceTM.clear
  compare : RawNatCompareTM.Register := {}
  cleaning : Bool := false
  deriving Fintype

abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Tapes := ∀ k, List (Alphabet k)

def expandSlot : GlobalRankExpandTM.Stack → Stack
  | .header .source => threshold
  | k => .inr k

def expandPhase : StackPhaseLink.Phase GlobalRankExpandTM.Alphabet GlobalRankExpandTM.Label
    GlobalRankExpandTM.Register Alphabet Label Register where
  slot := expandSlot
  alphabet k := by
    cases k with
    | header k => cases k <;> rfl
    | remaining | arity | backward => rfl
  load := Register.expand
  save expand := {expand}
  label := .expand
  stop := .compileStart

def compilerPhase : StackPhaseLink.Phase RankInstanceTM.Alphabet RankInstanceTM.Label
    RankInstanceTM.Register Alphabet Label Register where
  slot k := .inl (.work k)
  alphabet := fun _ => rfl
  load := Register.compiler
  save compiler := {compiler}
  label := .compile
  stop := .compareStart

def comparePhase : StackPhaseLink.Phase RawNatCompareTM.Alphabet RawNatCompareTM.Label
    RawNatCompareTM.Register Alphabet Label Register where
  slot k := .inl (ActualRankValueQueryTM.compareSlot k)
  alphabet k := ActualRankValueQueryTM.comparePhase.alphabet k
  load := Register.compare
  save compare := {compare}
  label := .compare
  stop := .record

def clearPhase : StackPhaseLink.Phase Alphabet (StackClearTM.Label garbage) Bool Alphabet Label Register where
  slot := id
  alphabet := fun _ => rfl
  load := Register.cleaning
  save cleaning := {cleaning}
  label := .erase
  stop := .finish

def instructions : Label → Code
  | .ask => .halt
  | .expand l => StackPhaseLink.code expandPhase (GlobalRankExpandTM.instructions l)
  | .compileStart => .load (fun _ => {}) (.goto fun _ => .compile RankInstanceTM.machine.main)
  | .compile l => StackPhaseLink.code compilerPhase (RankInstanceTM.instructions l)
  | .compareStart => .load (fun _ => {}) (.goto fun _ => .compare (.reverse false))
  | .compare l => StackPhaseLink.code comparePhase (RawNatCompareTM.instructions l)
  | .record => .push result (fun r => r.compare.le) (.load (fun _ => {}) (.goto fun _ => .erase 0))
  | .erase l => StackPhaseLink.code clearPhase (StackClearTM.instructions garbage l)
  | .finish => .halt

def calls : Label → Bool | .ask => true | _ => false

def resume (_ : Label) : Code := .load (fun _ => {}) (.goto fun _ => .expand GlobalRankExpandTM.machine.main)

abbrev machine : BitValueOracleTime.Machine where
  K := Stack
  k₀ := threshold
  k₁ := result
  Γ := Alphabet
  Λ := Label
  main := .ask
  σ := Register
  initialState := {}
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  queryStack := threshold
  queryAlphabet := Equiv.refl Bool
  replyStack := reply
  replyAlphabet := Equiv.refl Bool
  calls := calls
  resume := resume

def lengthBound (n : Nat) := GlobalRankEncoding.lengthBound n

def freshBound (expandPush compilePush n : Nat) :=
  lengthBound n + GlobalRankExpandTM.timeBound n * expandPush +
    ActualRankValueQueryTM.compileClock (lengthBound n) * compilePush

def clockAt (expandPush compilePush count n : Nat) :=
  1 + GlobalRankExpandTM.timeBound n + 1 + ActualRankValueQueryTM.compileClock (lengthBound n) + 1 +
    RawNatCompareTM.timeBound (lengthBound n) n + 1 + (count * (freshBound expandPush compilePush n + 2) + 1) + 1

def clock := clockAt (StackRunSize.machineBound GlobalRankExpandTM.machine)
  (StackRunSize.machineBound RankInstanceTM.machine) garbage.length

end

end NPOracle.GlobalRankValueQueryTM
