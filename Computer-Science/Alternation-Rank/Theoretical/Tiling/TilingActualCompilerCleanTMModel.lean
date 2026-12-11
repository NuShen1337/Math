import Theoretical.Tiling.TilingActualCompilerTMModel
import Theoretical.Machines.Core.StackClearTMModel

namespace NPOracle.GridTiling.TilingActualCompilerCleanTM

open Turing

noncomputable section

abbrev Stack := TilingActualCompilerTM.Stack
abbrev Alphabet := TilingActualCompilerTM.Alphabet
def output : Stack := TilingActualCompilerTM.output
def clearSlots : List Stack := (Finset.univ.erase output).toList

inductive Label where
  | compilation (l : TilingActualCompilerTM.Label) | eraseStart
  | erase (l : StackClearTM.Label clearSlots) | done
  deriving DecidableEq, Fintype

abbrev Register := TilingActualCompilerTM.Register ⊕ Bool
abbrev Code := TM2.Stmt Alphabet Label Register
abbrev Cfg := TM2.Cfg Alphabet Label Register
abbrev Tapes := (k : Stack) → List (Alphabet k)

def initialState : Register := .inl TilingActualCompilerTM.machine.initialState

def compilationPhase : StackPhaseLink.Phase Alphabet TilingActualCompilerTM.Label TilingActualCompilerTM.Register Alphabet Label Register where
  slot := id
  alphabet _ := rfl
  load := Sum.elim id (fun _ => TilingActualCompilerTM.machine.initialState)
  save := .inl
  label := .compilation
  stop := .eraseStart

def erasePhase : StackPhaseLink.Phase Alphabet (StackClearTM.Label clearSlots) Bool Alphabet Label Register where
  slot := id
  alphabet _ := rfl
  load := Sum.elim (fun _ => false) id
  save := .inr
  label := .erase
  stop := .done

def instructions : Label → Code
  | .compilation l => StackPhaseLink.code compilationPhase (TilingActualCompilerTM.instructions l)
  | .eraseStart => .load (fun _ => .inr false) (.goto fun _ => .erase 0)
  | .erase l => StackPhaseLink.code erasePhase (StackClearTM.instructions clearSlots l)
  | .done => .load (fun _ => initialState) .halt

def machine : FinTM2 where
  K := Stack
  k₀ := TilingActualCompilerTM.source
  k₁ := output
  Γ := Alphabet
  Λ := Label
  main := .compilation TilingActualCompilerTM.machine.main
  σ := Register
  initialState := initialState
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions

def coefficient (rate : Nat) : Nat := TilingActualCompilerTM.coefficient rate

def cleanCoefficient (rate : Nat) : Nat :=
  coefficient rate + clearSlots.length*(coefficient rate*StackRunSize.machineBound TilingActualCompilerTM.machine+2)+3

def time (rate : Nat) : Polynomial ℕ := Polynomial.C (cleanCoefficient rate) * (Polynomial.X+1)^8

end

end NPOracle.GridTiling.TilingActualCompilerCleanTM
