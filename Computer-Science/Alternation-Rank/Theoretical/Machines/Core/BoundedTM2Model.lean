import Mathlib.Computability.TuringMachine.Computable

namespace NPOracle.BoundedTM2

open Turing

variable {K Λ σ : Type} {Γ : K → Type}

/-- A single statement has no internal loops. This bound includes every
push that can be executed on any branch. -/
def pushBound : TM2.Stmt Γ Λ σ → Nat
  | .push _ _ next => pushBound next + 1
  | .peek _ _ next | .pop _ _ next | .load _ next => pushBound next
  | .branch _ yes no => max (pushBound yes) (pushBound no)
  | .goto _ | .halt => 0

def machinePushBound (machine : FinTM2) : Nat :=
  @Finset.univ machine.Λ machine.ΛFin |>.sup fun label => pushBound (machine.m label)

abbrev Tape (A : Type) (capacity : Nat) := Fin capacity → Option A

def encodeTape {A : Type} (capacity : Nat) (tape : List A) : Tape A capacity := fun i => tape[i.val]?

def headCell {A : Type} {capacity : Nat} (tape : Tape A capacity) : Option A :=
  if h : 0 < capacity then tape ⟨0, h⟩ else none

def pushCell {A : Type} {capacity : Nat} (symbol : A) (tape : Tape A capacity) : Tape A capacity :=
  fun i => if i.val = 0 then some symbol else tape ⟨i.val - 1, Nat.sub_le .. |>.trans_lt i.isLt⟩

def popCell {A : Type} {capacity : Nat} (tape : Tape A capacity) : Tape A capacity :=
  fun i => if h : i.val + 1 < capacity then tape ⟨i.val + 1, h⟩ else none

structure Configuration (Γ : K → Type) (Λ σ : Type) (capacity : Nat) where
  label : Option Λ
  register : σ
  cells : ∀ k, Tape (Γ k) capacity

def encode (capacity : Nat) (state : TM2.Cfg Γ Λ σ) : Configuration Γ Λ σ capacity :=
  ⟨state.l, state.var, fun k => encodeTape capacity (state.stk k)⟩

variable [DecidableEq K]

def executeStatement {capacity : Nat} :
    TM2.Stmt Γ Λ σ → σ → (∀ k, Tape (Γ k) capacity) → Configuration Γ Λ σ capacity
  | .push k f next, r, s => executeStatement next r (Function.update s k (pushCell (f r) (s k)))
  | .peek k f next, r, s => executeStatement next (f r (headCell (s k))) s
  | .pop k f next, r, s => executeStatement next (f r (headCell (s k))) (Function.update s k (popCell (s k)))
  | .load f next, r, s => executeStatement next (f r) s
  | .branch f yes no, r, s => if f r then executeStatement yes r s else executeStatement no r s
  | .goto f, r, s => ⟨some (f r), r, s⟩
  | .halt, r, s => ⟨none, r, s⟩

/-- A halted state is held fixed so the circuit can execute a common
clock independent of the actual halting time. -/
def stepCells {capacity : Nat} (code : Λ → TM2.Stmt Γ Λ σ) (state : Configuration Γ Λ σ capacity) :
    Configuration Γ Λ σ capacity :=
  match state.label with
  | none => state
  | some l => executeStatement (code l) state.register state.cells

def stepStutter (code : Λ → TM2.Stmt Γ Λ σ) (state : TM2.Cfg Γ Λ σ) : TM2.Cfg Γ Λ σ :=
  (TM2.step code state).getD state

def advance (machine : FinTM2) (state : machine.Cfg) : machine.Cfg := stepStutter machine.m state

end NPOracle.BoundedTM2
