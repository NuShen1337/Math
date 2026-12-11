import Theoretical.Rank.GlobalRankExpandTMModel
import Theoretical.Rank.RankSearchTMModel
import Theoretical.Machines.Core.StackPhaseLink

namespace NPOracle.GlobalRankSearchTM

open Turing StackPhaseLink

inductive Stack where
  | expand (k : GlobalRankExpandTM.Stack)
  | search (k : RankSearchTM.Stack)
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .expand k => GlobalRankExpandTM.Alphabet k
  | .search k => RankSearchTM.Alphabet k

inductive Label where
  | expand (l : GlobalRankExpandTM.Label)
  | search (l : RankSearchTM.Label)
  | afterExpand | finish
  deriving DecidableEq, Fintype

inductive Register where
  | expand (r : GlobalRankExpandTM.Register)
  | search (r : RankSearchTM.Register)
  deriving Fintype

abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Code := TM2.Stmt Alphabet Label Register

def expandRegister : Register → GlobalRankExpandTM.Register
  | .expand r => r
  | .search _ => GlobalRankExpandTM.clear

def searchRegister : Register → RankSearchTM.Register
  | .expand _ => .bit none
  | .search r => r

/-- The expansion output is the search input. The handoff changes only
the program counter and the finite register. -/
def searchSlot : RankSearchTM.Stack → Stack
  | .input => .expand (.header .source)
  | k => .search k

def expandPhase : Phase GlobalRankExpandTM.Alphabet GlobalRankExpandTM.Label GlobalRankExpandTM.Register
    Alphabet Label Register where
  slot := .expand
  alphabet _ := rfl
  load := expandRegister
  save := .expand
  label := .expand
  stop := .afterExpand

def searchPhase : Phase RankSearchTM.Alphabet RankSearchTM.Label RankSearchTM.Register Alphabet Label Register where
  slot := searchSlot
  alphabet k := by cases k <;> rfl
  load := searchRegister
  save := .search
  label := .search
  stop := .finish

def instructions : Label → Code
  | .expand l => code expandPhase (GlobalRankExpandTM.instructions l)
  | .search l => code searchPhase (RankSearchTM.instructions l)
  | .afterExpand =>
    .branch (fun r => (expandRegister r).accepted)
      (.load (fun _ => .search (.bit none)) (.goto fun _ => .search .copyInput))
      .halt
  | .finish => .halt

def machine : FinTM2 where
  K := Stack
  k₀ := .expand (.header .source)
  k₁ := .search (.search .output)
  Γ := Alphabet
  Λ := Label
  main := .expand (.header .queries)
  σ := Register
  initialState := .expand GlobalRankExpandTM.clear
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

def step (answer : List Bool → Bool) (c : Cfg) : Option Cfg :=
  match c.l with
  | some (.search (.search .ask)) => some ⟨some (.search (.search .drain)), .search (.bit none),
      Function.update c.stk (.search (.search (.source .selected)))
        (answer (c.stk (.search (.search .query))) :: c.stk (.search (.search (.source .selected))))⟩
  | _ => machine.step c

def timeBound (length : Nat) : Nat :=
  GlobalRankExpandTM.timeBound length + RankSearchTM.timeBound (5 * length) + 2

end NPOracle.GlobalRankSearchTM
