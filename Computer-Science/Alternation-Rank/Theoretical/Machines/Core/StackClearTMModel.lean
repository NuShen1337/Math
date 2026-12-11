import Mathlib.Computability.TuringMachine.Computable

namespace NPOracle.StackClearTM

open Turing StateTransition

variable {K : Type} {Γ : K → Type} [DecidableEq K]

abbrev Label (slots : List K) := Fin (slots.length+1)
abbrev Code (slots : List K) := TM2.Stmt Γ (Label slots) Bool
abbrev Cfg (slots : List K) := TM2.Cfg Γ (Label slots) Bool
abbrev Tapes := (k : K) → List (Γ k)

def instructions (slots : List K) (j : Label slots) : Code (Γ := Γ) slots :=
  if h : j.val < slots.length then
    .pop slots[j.val] (fun _ x => x.isSome)
      (.branch id (.load (fun _ => false) (.goto fun _ => j))
        (.load (fun _ => false) (.goto fun _ => ⟨j.val+1, by omega⟩)))
  else .load (fun _ => false) .halt

def machine [Fintype K] (slots : List K) (input output : K) [Fintype (Γ input)] : FinTM2 where
  K := K
  k₀ := input
  k₁ := output
  Γ := Γ
  Λ := Label slots
  main := 0
  σ := Bool
  initialState := false
  Γk₀Fin := inferInstanceAs (Fintype (Γ input))
  m := instructions slots

def ready (slots : List K) (j : Label slots) (s : Tapes (Γ := Γ)) : Cfg (Γ := Γ) slots :=
  ⟨some j, false, s⟩

def erased (slots : List K) (s : Tapes (Γ := Γ)) : Tapes (Γ := Γ) :=
  fun k => if k ∈ slots then [] else s k

def final (slots : List K) (s : Tapes (Γ := Γ)) : Cfg (Γ := Γ) slots := ⟨none, false, erased slots s⟩

end NPOracle.StackClearTM
