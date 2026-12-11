import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Tactic.DeriveFintype

namespace NPOracle.StackSnapshotTM

open Turing

variable {K : Type} {Γ : K → Type} [DecidableEq K]

inductive Stack (K : Type) where
  | source (k : K) | scratch (k : K) | target (k : K)
  deriving DecidableEq, Fintype

abbrev Stack.slot : Stack K → K
  | .source k | .scratch k | .target k => k

abbrev Alphabet (Γ : K → Type) (k : Stack K) := Γ k.slot
abbrev Register (Γ : K → Type) := Option ((k : K) × Γ k)
abbrev Label (slots : List K) := Fin (slots.length+1) × Bool
abbrev Cfg (slots : List K) (Γ : K → Type) := TM2.Cfg (Alphabet Γ) (Label slots) (Register Γ)
abbrev Code (slots : List K) (Γ : K → Type) := TM2.Stmt (Alphabet Γ) (Label slots) (Register Γ)
abbrev Bank (Γ : K → Type) := (k : K) → List (Γ k)

variable [(k : K) → Inhabited (Γ k)]

def saved (k : K) : Register Γ → Γ k
  | none => default
  | some ⟨j, x⟩ => if e : j = k then e ▸ x else default

def move (slots : List K) (l : Label slots) : Code slots Γ := .load (fun _ => none) (.goto fun _ => l)

def instructions (slots : List K) (l : Label slots) : Code slots Γ :=
  if h : l.1.val < slots.length then
    let k := slots[l.1.val]
    if l.2 then
      .pop (.scratch k) (fun _ x => x.map (Sigma.mk k)) (.branch Option.isSome
        (.push (.source k) (saved k) (.push (.target k) (saved k) (move slots l)))
        (move slots (⟨l.1.val+1, by omega⟩, false)))
    else
      .pop (.source k) (fun _ x => x.map (Sigma.mk k)) (.branch Option.isSome
        (.push (.scratch k) (saved k) (move slots l)) (move slots (l.1, true)))
  else .halt

def machine [Fintype K] [(k : K) → Fintype (Γ k)] (slots : List K) (input output : K) : FinTM2 where
  K := Stack K
  k₀ := .source input
  k₁ := .target output
  Γ := Alphabet Γ
  Λ := Label slots
  main := (0, false)
  σ := Register Γ
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype (Γ input))
  m := instructions slots

def config (slots : List K) (l : Option (Label slots)) (src scratch dest : Bank Γ) : Cfg slots Γ :=
  ⟨l, none, fun | .source k => src k | .scratch k => scratch k | .target k => dest k⟩

def ready (slots : List K) (l : Label slots) (src scratch dest : Bank Γ) : Cfg slots Γ :=
  config slots (some l) src scratch dest

def targets (slots : List K) (src dest : Bank Γ) : Bank Γ :=
  fun k => if k ∈ slots then src k ++ dest k else dest k

end NPOracle.StackSnapshotTM
