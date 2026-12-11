import Theoretical.Machines.Core.StackClearTMModel
import Theoretical.Machines.Core.StackPhaseLink
import Theoretical.Machines.Core.StackRunSizeModel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace NPOracle.BitMachineClean

open Turing Polynomial

noncomputable def workSlots (M : FinTM2) : List M.K :=
  letI := M.kFin
  letI := M.kDecidableEq
  (Finset.univ.erase M.k₁).toList

inductive Label (Q : Type) (n : Nat) where
  | work (q : Q) | clear (idx : Fin (n + 1)) | startClear | finish
  deriving Fintype

abbrev Code (M : FinTM2) (slots : List M.K) :=
  TM2.Stmt M.Γ (Label M.Λ slots.length) (M.σ ⊕ Bool)
abbrev Cfg (M : FinTM2) (slots : List M.K) :=
  TM2.Cfg M.Γ (Label M.Λ slots.length) (M.σ ⊕ Bool)

def workPhase (M : FinTM2) (slots : List M.K) :
    StackPhaseLink.Phase M.Γ M.Λ M.σ M.Γ (Label M.Λ slots.length) (M.σ ⊕ Bool) where
  slot := id
  alphabet _ := rfl
  load := Sum.elim id (fun _ => M.initialState)
  save := .inl
  label := .work
  stop := .startClear

def clearPhase (M : FinTM2) (slots : List M.K) :
    StackPhaseLink.Phase M.Γ (StackClearTM.Label slots) Bool M.Γ (Label M.Λ slots.length) (M.σ ⊕ Bool) where
  slot := id
  alphabet _ := rfl
  load := Sum.elim (fun _ => false) id
  save := .inr
  label := .clear
  stop := .finish

def instructions (M : FinTM2) (slots : List M.K) : Label M.Λ slots.length → Code M slots
  | .work l => StackPhaseLink.code (workPhase M slots) (M.m l)
  | .clear j => StackPhaseLink.code (clearPhase M slots) (StackClearTM.instructions slots j)
  | .startClear => .load (fun _ => .inr false) (.goto fun _ => .clear 0)
  | .finish => .load (fun _ => .inl M.initialState) .halt

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin in
abbrev machine (M : FinTM2) (slots : List M.K) : FinTM2 where
  K := M.K
  k₀ := M.k₀
  k₁ := M.k₁
  Γ := M.Γ
  Λ := Label M.Λ slots.length
  main := .work M.main
  σ := M.σ ⊕ Bool
  initialState := .inl M.initialState
  Γk₀Fin := M.Γk₀Fin
  m := instructions M slots

noncomputable def clock (M : FinTM2) (time : Polynomial Nat) : Polynomial Nat :=
  time + C (workSlots M).length * (X + time * C (StackRunSize.machineBound M) + 1) + 3

end NPOracle.BitMachineClean
