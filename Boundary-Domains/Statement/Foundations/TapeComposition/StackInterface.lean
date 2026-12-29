import Statement.Foundations.TapeComposition.TapeRelocation
import Mathlib.Data.Fintype.Sum

/-! # A common stack for the first output and the second input -/

noncomputable section
namespace BoundaryDomains.FiniteTape

open Turing TM2

/-- Exactly the input stack of the second machine is shared. -/
abbrev Slots (M N : FinTM2) := M.K ⊕ {k : N.K // k ≠ N.k₀}

def symbol (M N : FinTM2) : Slots M N → Type
  | .inl k => M.Γ k
  | .inr k => N.Γ k.val

def firstPort (M N : FinTM2) :
    Relocation M.Γ M.Λ M.σ (symbol M N) (M.Λ ⊕ N.Λ) (M.σ × N.σ) where
  wire := Sum.inl
  letters k := Equiv.refl (M.Γ k)
  tag := Sum.inl
  exit := some (.inr N.main)
  pack x := (x,N.initialState)
  read := Prod.fst

variable {M N : FinTM2} (e : N.Γ N.k₀ ≃ M.Γ M.k₁)

def socket (i : N.K) : Σ j : Slots M N, N.Γ i ≃ symbol M N j :=
  if h : i = N.k₀ then ⟨.inl M.k₁,by subst i; exact e⟩
  else ⟨.inr ⟨i,h⟩,Equiv.refl _⟩

def secondPort :
    Relocation N.Γ N.Λ N.σ (symbol M N) (M.Λ ⊕ N.Λ) (M.σ × N.σ) where
  wire i := (socket e i).1
  letters i := (socket e i).2
  tag := Sum.inr
  exit := none
  pack y := (M.initialState,y)
  read := Prod.snd

end BoundaryDomains.FiniteTape
