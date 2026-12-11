import Theoretical.Tiling.TilingActualStartModel
import Theoretical.Tiling.TilingActualSuffixTMModel
import Theoretical.Tiling.TilingLastSignTMModel
import Theoretical.Rank.GlobalRankExpandTMModel

namespace NPOracle.GridTiling.TilingActualCompilerTM

open Turing

noncomputable section

inductive Stack where
  | prepared (k : TilingCompilationTM.Stack) | suffix (k : TilingActualSuffixTM.Stack)
  | signs (k : TilingLastSignTM.Stack) | global (k : GlobalRankExpandTM.Stack)
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .prepared k => TilingCompilationTM.Alphabet k
  | .suffix k => TilingActualSuffixTM.Alphabet k
  | .signs k => TilingLastSignTM.Alphabet k
  | .global k => GlobalRankExpandTM.Alphabet k

inductive Label where
  | prepared (l : TilingCompilationTM.Label) | afterPrep
  | suffix (l : TilingActualSuffixTM.Label) | copyHeader
  | signs (l : TilingLastSignTM.Label) | startLocals
  | global (l : GlobalRankExpandTM.Label) | stop
  deriving DecidableEq, Fintype

inductive Register where
  | prepared (r : TilingCompilationTM.Register)
  | suffix (r : Option Bool)
  | signs (r : Option Bool)
  | global (r : GlobalRankExpandTM.Register)
  deriving Fintype

abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Tapes := ∀ k : Stack, List (Alphabet k)

def source : Stack := .prepared (.seed (.raw TilingRuleInputTM.source))
def output : Stack := .global (.header .source)

def preparedPhase : StackPhaseLink.Phase TilingCompilationTM.Alphabet TilingCompilationTM.Label
    TilingCompilationTM.Register Alphabet Label Register where
  slot := .prepared
  alphabet _ := rfl
  load := fun | .prepared r => r | _ => TilingCompilationTM.machine.initialState
  save := .prepared
  label := .prepared
  stop := .afterPrep

def suffixSlot : TilingActualSuffixTM.Stack → Stack
  | .arity => .prepared (.role .queries)
  | .formula => .prepared (.frame .output)
  | .threshold => .prepared (.seed (.raw (.arithmetic .threshold)))
  | .output => output
  | k => .suffix k

def suffixPhase : StackPhaseLink.Phase TilingActualSuffixTM.Alphabet TilingActualSuffixTM.Label (Option Bool)
    Alphabet Label Register where
  slot := suffixSlot
  alphabet k := by cases k <;> rfl
  load := fun | .suffix r => r | _ => none
  save := .suffix
  label := .suffix
  stop := .copyHeader

def signsSlot : TilingLastSignTM.Stack → Stack
  | .source => .prepared (.sign .output)
  | .reverse => .global .backward
  | k => .signs k

def signsPhase : StackPhaseLink.Phase TilingLastSignTM.Alphabet TilingLastSignTM.Label (Option Bool)
    Alphabet Label Register where
  slot := signsSlot
  alphabet k := by cases k <;> rfl
  load := fun | .signs r => r | _ => none
  save := .signs
  label := .signs
  stop := .startLocals

def globalPhase : StackPhaseLink.Phase GlobalRankExpandTM.Alphabet GlobalRankExpandTM.Label GlobalRankExpandTM.Register
    Alphabet Label Register where
  slot := .global
  alphabet _ := rfl
  load := fun | .global r => r | _ => GlobalRankExpandTM.clear
  save := .global
  label := .global
  stop := .stop

def preparedValid : Register → Bool
  | .prepared (.sign _) => true
  | _ => false

def headerUnit : Register → Bool
  | .suffix (some true) => true
  | _ => false

def instructions : Label → Code
  | .prepared l => StackPhaseLink.code preparedPhase (TilingActualStart.instructions l)
  | .afterPrep => .branch preparedValid
      (.load (fun _ => .suffix none) (.goto fun _ => .suffix .start)) .halt
  | .suffix l => StackPhaseLink.code suffixPhase (TilingActualSuffixTM.instructions l)
  | .copyHeader => .pop (.suffix .retained) (fun _ u => .suffix (some u.isSome))
      (.branch headerUnit
        (.push (.signs .width) (fun _ => ()) (.push (.global .remaining) (fun _ => ())
          (.push (.global .backward) (fun _ => true) (.load (fun _ => .suffix none) (.goto fun _ => .copyHeader)))))
        (.push (.global .backward) (fun _ => true) (.push (.global .backward) (fun _ => false)
          (.load (fun _ => .signs none) (.goto fun _ => .signs .count)))))
  | .signs l => StackPhaseLink.code signsPhase (TilingLastSignTM.instructions l)
  | .startLocals => .load (fun _ => .global GlobalRankExpandTM.clear) (.goto fun _ => .global .nextLocal)
  | .global l => StackPhaseLink.code globalPhase (GlobalRankExpandTM.instructions l)
  | .stop => .halt

def machine : FinTM2 where
  K := Stack
  k₀ := source
  k₁ := output
  Γ := Alphabet
  Λ := Label
  main := .prepared TilingCompilationTM.machine.main
  σ := Register
  initialState := .prepared TilingCompilationTM.machine.initialState
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

def coefficient (rate : Nat) : Nat :=
  TilingCompilationTM.seedCoefficient + TilingTileRowsTM.rowsClockCoefficient rate + 300000

def timeBound (rate len : Nat) : Nat := coefficient rate*(len+1)^8

end

end NPOracle.GridTiling.TilingActualCompilerTM
