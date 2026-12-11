import Theoretical.Machines.Core.StackPhaseLink
import Theoretical.Machines.Core.StackRunSizeModel
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.DeriveFintype

namespace NPOracle.BitMachineCompose

open Turing

abbrev Slot (A B : FinTM2) := A.K ⊕ Option B.K

abbrev Alphabet (A B : FinTM2) : Slot A B → Type
  | .inl k => A.Γ k
  | .inr (some k) => B.Γ k
  | .inr none => Bool

abbrev Register (A B : FinTM2) := A.σ ⊕ B.σ ⊕ Option Bool

inductive Label (L R : Type) where
  | first (l : L) | second (l : R) | begin | save | restore | finish
  deriving Fintype

abbrev Code (A B : FinTM2) := TM2.Stmt (Alphabet A B) (Label A.Λ B.Λ) (Register A B)
abbrev Cfg (A B : FinTM2) := TM2.Cfg (Alphabet A B) (Label A.Λ B.Λ) (Register A B)

def firstPhase (A B : FinTM2) : StackPhaseLink.Phase A.Γ A.Λ A.σ (Alphabet A B) (Label A.Λ B.Λ) (Register A B) where
  slot := .inl
  alphabet _ := rfl
  load := Sum.elim id (fun _ => A.initialState)
  save := .inl
  label := .first
  stop := .begin

def secondPhase (A B : FinTM2) : StackPhaseLink.Phase B.Γ B.Λ B.σ (Alphabet A B) (Label A.Λ B.Λ) (Register A B) where
  slot k := .inr (some k)
  alphabet _ := rfl
  load := Sum.elim (fun _ => B.initialState) (Sum.elim id (fun _ => B.initialState))
  save b := .inr (.inl b)
  label := .second
  stop := .finish

def digit {A B : FinTM2} : Register A B → Option Bool := Sum.elim (fun _ => none) (Sum.elim (fun _ => none) id)

def jump {A B : FinTM2} (label : Label A.Λ B.Λ) : Code A B := .load (fun _ => .inr (.inr none)) (.goto fun _ => label)

/-- The bridge empties the first output tape into a reversed bit tape,
then restores the bits in the second machine's input alphabet. -/
def instructions (A B : FinTM2) (out : A.Γ A.k₁ ≃ Bool) (inp : B.Γ B.k₀ ≃ Bool) : Label A.Λ B.Λ → Code A B
  | .first l => StackPhaseLink.code (firstPhase A B) (A.m l)
  | .second l => StackPhaseLink.code (secondPhase A B) (B.m l)
  | .begin => jump .save
  | .save => .pop (.inl A.k₁) (fun _ v => .inr (.inr (v.map out)))
      (.branch (fun r => (digit r).isSome) (.push (.inr none) (fun r => (digit r).getD false) (jump .save)) (jump .restore))
  | .restore => .pop (.inr none) (fun _ v => .inr (.inr v))
      (.branch (fun r => (digit r).isSome) (.push (.inr (some B.k₀)) (fun r => inp.symm ((digit r).getD false)) (jump .restore))
        (.load (fun _ => .inr (.inl B.initialState)) (.goto fun _ => .second B.main)))
  | .finish => .load (fun _ => .inl A.initialState) .halt

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin in
abbrev machine (A B : FinTM2) (out : A.Γ A.k₁ ≃ Bool) (inp : B.Γ B.k₀ ≃ Bool) : FinTM2 where
  K := Slot A B
  k₀ := .inl A.k₀
  k₁ := .inr (some B.k₁)
  Γ := Alphabet A B
  Λ := Label A.Λ B.Λ
  main := .first A.main
  σ := Register A B
  initialState := .inl A.initialState
  Γk₀Fin := A.Γk₀Fin
  m := instructions A B out inp

def tapes (A B : FinTM2) (src : List (A.Γ A.k₁)) (scratch : List Bool) (dst : List (B.Γ B.k₀)) :
    (k : Slot A B) → List (Alphabet A B k)
  | .inl k => (haltList A src).stk k
  | .inr none => scratch
  | .inr (some k) => (initList B dst).stk k

def bridge (A B : FinTM2) (label : Label A.Λ B.Λ) (src : List (A.Γ A.k₁))
    (scratch : List Bool) (dst : List (B.Γ B.k₀)) : Cfg A B :=
  ⟨some label, .inr (.inr none), tapes A B src scratch dst⟩

open Polynomial in
noncomputable def sizeBound {f : List Bool → List Bool} (A : TM2ComputableInPolyTime id id f) : Polynomial Nat :=
  X + A.time * C (StackRunSize.machineBound A.tm)

end NPOracle.BitMachineCompose
