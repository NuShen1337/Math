import Theoretical.Rank.RankInstanceTMModel
import Theoretical.Rank.RankBisectionTMModel

namespace NPOracle.RankSearchTM

open Turing

inductive Stack where
  | input | scratch
  | compiler (k : RankInstanceTM.Stack)
  | search (k : RankBisectionTM.Stack)
  deriving DecidableEq, Fintype

abbrev Alphabet : Stack → Type
  | .input | .scratch => Bool
  | .compiler k => RankInstanceTM.Alphabet k
  | .search k => RankBisectionTM.Alphabet k

inductive Label where
  | copyInput | restoreInput | afterCompiler | trim | loadWidth
  | compiler (l : RankInstanceTM.Label)
  | search (l : RankBisectionTM.Label)
  deriving DecidableEq, Fintype

inductive Register where
  | bit (value : Option Bool)
  | compiler (value : RankInstanceTM.Register)
  deriving Fintype

abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register

def compilerState : Register → RankInstanceTM.Register
  | .compiler r => r
  | .bit _ => RankInstanceTM.clear

def bitState : Register → Option Bool
  | .bit b => b
  | .compiler _ => none

def liftCompiler : RankInstanceTM.Code → Code
  | .push k f q => .push (.compiler k) (fun r => f (compilerState r)) (liftCompiler q)
  | .peek k f q => .peek (.compiler k) (fun r b => .compiler (f (compilerState r) b)) (liftCompiler q)
  | .pop k f q => .pop (.compiler k) (fun r b => .compiler (f (compilerState r) b)) (liftCompiler q)
  | .load f q => .load (fun r => .compiler (f (compilerState r))) (liftCompiler q)
  | .branch f yes no => .branch (fun r => f (compilerState r)) (liftCompiler yes) (liftCompiler no)
  | .goto f => .goto fun r => .compiler (f (compilerState r))
  | .halt => .goto fun _ => .afterCompiler

def liftSearch : RankBisectionTM.Code → Code
  | .push k f q => .push (.search k) (fun r => f (bitState r)) (liftSearch q)
  | .peek k f q => .peek (.search k) (fun r b => .bit (f (bitState r) b)) (liftSearch q)
  | .pop k f q => .pop (.search k) (fun r b => .bit (f (bitState r) b)) (liftSearch q)
  | .load f q => .load (fun r => .bit (f (bitState r))) (liftSearch q)
  | .branch f yes no => .branch (fun r => f (bitState r)) (liftSearch yes) (liftSearch no)
  | .goto f => .goto fun r => .search (f (bitState r))
  | .halt => .halt

def jump (l : Label) : Code := .load (fun _ => .bit none) (.goto fun _ => l)

def instructions : Label → Code
  | .copyInput =>
    .pop .input (fun _ b => .bit b)
      (.branch (fun r => (bitState r).isSome)
        (.push .scratch (fun r => (bitState r).getD false)
          (.push (.search (.source .header)) (fun r => (bitState r).getD false) (jump .copyInput)))
        (jump .restoreInput))
  | .restoreInput =>
    .pop .scratch (fun _ b => .bit b)
      (.branch (fun r => (bitState r).isSome)
        (.push (.compiler (.compiler .source)) (fun r => (bitState r).getD false) (jump .restoreInput))
        (.load (fun _ => .compiler RankInstanceTM.clear) (.goto fun _ => .compiler (.header .queries))))
  | .compiler l => liftCompiler (RankInstanceTM.instructions l)
  | .afterCompiler => .branch (fun r => (compilerState r).accepted) (jump .trim) (.load (fun _ => .bit none) .halt)
  | .trim =>
    .pop (.compiler (.compiler .source)) (fun _ b => .bit b)
      (.branch (fun r => (bitState r).isSome)
        (.pop (.search (.source .header)) (fun r _ => r) (jump .trim))
        (jump .loadWidth))
  | .loadWidth =>
    .pop (.compiler .arity) (fun _ u => .bit (some u.isSome))
      (.branch (fun r => (bitState r).getD false)
        (.push (.search (.source .pending)) (fun _ => false) (jump .loadWidth))
        (jump (.search .beginRound)))
  | .search l => liftSearch (RankBisectionTM.instructions l)

def machine : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .search .output
  Γ := Alphabet
  Λ := Label
  main := .copyInput
  σ := Register
  initialState := .bit none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

/-- The only oracle transition is the bisection subroutine's query state. -/
def step (answer : List Bool → Bool) (c : Cfg) : Option Cfg :=
  match c.l with
  | some (.search .ask) => some ⟨some (.search .drain), .bit none,
      Function.update c.stk (.search (.source .selected))
        (answer (c.stk (.search .query)) :: c.stk (.search (.source .selected)))⟩
  | _ => machine.step c

def timeBound (length : Nat) : Nat :=
  80 * (length + 1) ^ 3 + 4 * (length + 1) + 2 + 12 * (length + 1) * (2 * length + 2)

end NPOracle.RankSearchTM
