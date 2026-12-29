import Mathlib.Computability.TuringMachine.Computable

/-! # Relocating a TM2 program into a larger set of stacks and states -/

noncomputable section
namespace BoundaryDomains.FiniteTape

open Turing TM2

variable {K J Λ L σ V : Type} {Γ : K → Type} {Δ : J → Type}

/-- The return address replaces halt when a further computation follows.
The other component of the combined register is idle during each run. -/
structure Relocation (Γ : K → Type) (Λ σ : Type) (Δ : J → Type) (L V : Type) where
  wire : K → J
  letters : ∀ k, Γ k ≃ Δ (wire k)
  tag : Λ → L
  exit : Option L
  pack : σ → V
  read : V → σ

variable (R : Relocation Γ Λ σ Δ L V)

def Relocation.jump : Option Λ → Option L
  | some a => some (R.tag a)
  | none => R.exit

def Relocation.translate : Stmt Γ Λ σ → Stmt Δ L V
  | .push i f q => .push (R.wire i) (fun v => R.letters i (f (R.read v))) (Relocation.translate q)
  | .peek i f q => .peek (R.wire i)
      (fun v a => R.pack (f (R.read v) (a.map (R.letters i).symm))) (Relocation.translate q)
  | .pop i f q => .pop (R.wire i)
      (fun v a => R.pack (f (R.read v) (a.map (R.letters i).symm))) (Relocation.translate q)
  | .load f q => .load (fun v => R.pack (f (R.read v))) (Relocation.translate q)
  | .branch f p q => .branch (fun v => f (R.read v)) (Relocation.translate p) (Relocation.translate q)
  | .goto f => .goto (fun v => R.tag (f (R.read v)))
  | .halt => match R.exit with
    | none => .halt
    | some b => .goto (fun _ => b)

/-- A description of the combined stacks used in the simulation proof.
No instruction scans the stacks to construct this description. -/
def Relocation.word (s : ∀ i, List (Γ i)) (i : K) (j : J) (h : R.wire i = j) :
    List (Δ j) :=
  h ▸ (s i).map (R.letters i)

open scoped Classical in
def Relocation.stacks (s : ∀ i, List (Γ i)) (j : J) : List (Δ j) :=
  if h : ∃ i, R.wire i = j then R.word s h.choose j h.choose_spec else []

def Relocation.lift (c : Cfg Γ Λ σ) : Cfg Δ L V :=
  ⟨R.jump c.l,R.pack c.var,R.stacks c.stk⟩

end BoundaryDomains.FiniteTape
