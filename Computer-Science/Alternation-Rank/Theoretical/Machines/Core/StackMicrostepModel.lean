import Theoretical.Rank.NondeterministicTimeModel

namespace NPOracle.StackMicrostep

open Turing

variable {K Λ σ Choice : Type} {Γ : K → Type}

abbrev Stacks (Γ : K → Type) := (k : K) → List (Γ k)
abbrev Heads (Γ : K → Type) := (k : K) → Option (Γ k)

/-- One atomic update touches at most one stack. -/
inductive StackAction (Γ : K → Type)
  | keep
  | push (slot : K) (symbol : Γ slot)
  | pop (slot : K)

def StackAction.apply [DecidableEq K] (action : StackAction Γ) (tapes : Stacks Γ) : Stacks Γ :=
  match action with
  | .keep => tapes
  | .push slot symbol => Function.update tapes slot (symbol :: tapes slot)
  | .pop slot => Function.update tapes slot (tapes slot).tail

inductive Phase (Γ : K → Type) (Λ σ : Type)
  | ready (label : Option Λ)
  | execute (statement : TM2.Stmt Γ Λ σ)

structure Control (Γ : K → Type) (Λ σ : Type) where
  phase : Phase Γ Λ σ
  register : σ

structure State (Γ : K → Type) (Λ σ : Type) where
  control : Control Γ Λ σ
  tapes : Stacks Γ

def State.ofTM2 (s : TM2.Cfg Γ Λ σ) : State Γ Λ σ :=
  ⟨⟨.ready s.l, s.var⟩, s.stk⟩

def State.pending (s : TM2.Stmt Γ Λ σ) (r : σ) (tapes : Stacks Γ) : State Γ Λ σ :=
  ⟨⟨.execute s, r⟩, tapes⟩

abbrev Program (Γ : K → Type) (Λ σ Choice : Type) := Choice → Λ → TM2.Stmt Γ Λ σ

/-- A choice is consumed at a TM₂ instruction boundary. Within the
instruction, the current control and stack heads determine the update. -/
def plan (program : Program Γ Λ σ Choice) (choice : Option Choice) (q : Control Γ Λ σ) (heads : Heads Γ) :
    Option (Control Γ Λ σ × StackAction Γ) :=
  let r := q.register
  match q.phase with
  | .ready none => some (q, .keep)
  | .ready (some l) => choice.map fun a => (⟨.execute (program a l), r⟩, .keep)
  | .execute statement => some <| match statement with
    | .push k f next => (⟨.execute next, r⟩, .push k (f r))
    | .peek k f next => (⟨.execute next, f r (heads k)⟩, .keep)
    | .pop k f next => (⟨.execute next, f r (heads k)⟩, .pop k)
    | .load f next => (⟨.execute next, f r⟩, .keep)
    | .branch f yes no => (⟨.execute (if f r then yes else no), r⟩, .keep)
    | .goto f => (⟨.ready (some (f r)), r⟩, .keep)
    | .halt => (⟨.ready none, r⟩, .keep)

variable [DecidableEq K]

def transition (program : Program Γ Λ σ Choice) (choice : Option Choice) (s : State Γ Λ σ) :
    Option (State Γ Λ σ) :=
  (plan program choice s.control (fun k => (s.tapes k).head?)).map fun (q, action) =>
    ⟨q, action.apply s.tapes⟩

/-- Interpret a partly executed statement by finishing its remaining
operations. At an instruction boundary this recovers the TM₂ state. -/
def State.collapse (s : State Γ Λ σ) : TM2.Cfg Γ Λ σ :=
  match s.control.phase with
  | .ready label => ⟨label, s.control.register, s.tapes⟩
  | .execute code => TM2.stepAux code s.control.register s.tapes

def statementClock : TM2.Stmt Γ Λ σ → Nat
  | .push _ _ next | .peek _ _ next | .pop _ _ next | .load _ next => statementClock next + 1
  | .branch _ yes no => max (statementClock yes) (statementClock no) + 1
  | .goto _ | .halt => 1

end NPOracle.StackMicrostep
