import Mathlib.Computability.TuringMachine.Computable

/-! # The largest number of pushes along one instruction path -/

noncomputable section
namespace BoundaryDomains.FiniteTape

open Turing TM2

variable {K Λ σ : Type} {Γ : K → Type}

def pushes : Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushes q + 1
  | .peek _ _ q => pushes q
  | .pop _ _ q => pushes q
  | .load _ q => pushes q
  | .branch _ p q => max (pushes p) (pushes q)
  | .goto _ => 0
  | .halt => 0

def pushBound (M : FinTM2) : ℕ :=
  (@Finset.univ M.Λ M.ΛFin).sup (fun a => pushes (M.m a))

def lengthBudget (M : FinTM2) (p : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.X + p * Polynomial.C (pushBound M)

def jointBudget (M : FinTM2) (p q : Polynomial ℕ) : Polynomial ℕ :=
  p + q.comp (lengthBudget M p)

end BoundaryDomains.FiniteTape
