import Theoretical.Machines.Core.ClockedTM2BudgetModel
import Theoretical.Machines.Core.StackPhaseLink

namespace NPOracle.ClockedTM2Budget.Machine

open Turing

variable {K Λ σ Choice : Type}

inductive Slot (K : Type)
  | base (key : K)
  | fuel
  | scratch
  deriving DecidableEq

instance [Fintype K] : Fintype (Slot K) :=
  Fintype.ofEquiv (Option (Option K)) {
    toFun := fun | none => .fuel | some none => .scratch | some (some k) => .base k
    invFun := fun | .fuel => none | .scratch => some none | .base k => some (some k)
    left_inv := by rintro (_ | (_ | _)) <;> rfl
    right_inv := by intro slot; cases slot <;> rfl }

abbrev Alphabet (Γ : K → Type) : Slot K → Type
  | .base k => Γ k
  | .fuel | .scratch => Bool

inductive Label (Λ : Type)
  | borrow (base : Λ)
  | restore (base : Λ)
  | execute (base : Λ)
  | finish
  deriving DecidableEq

instance [Fintype Λ] : Fintype (Label Λ) :=
  Fintype.ofEquiv (Option (Λ ⊕ Λ ⊕ Λ)) {
    toFun := fun
      | none => .finish
      | some (.inl l) => .borrow l
      | some (.inr (.inl l)) => .restore l
      | some (.inr (.inr l)) => .execute l
    invFun := fun
      | .finish => none
      | .borrow l => some (.inl l)
      | .restore l => some (.inr (.inl l))
      | .execute l => some (.inr (.inr l))
    left_inv := by rintro (_ | (_ | (_ | _))) <;> rfl
    right_inv := by intro label; cases label <;> rfl }

structure Register (σ : Type) where
  base : σ
  digit : Option Bool := none
  rejected : Bool := false
  deriving Fintype

variable {Γ : K → Type}

abbrev Code (Γ : K → Type) (Λ σ : Type) := TM2.Stmt (Alphabet Γ) (Label Λ) (Register σ)
abbrev Cfg (Γ : K → Type) (Λ σ : Type) := TM2.Cfg (Alphabet Γ) (Label Λ) (Register σ)
abbrev Tapes (Γ : K → Type) := ∀ k, List (Γ k)

def embed : StackPhaseLink.Phase Γ Λ σ (Alphabet Γ) (Label Λ) (Register σ) where
  slot := .base
  alphabet _ := rfl
  load := Register.base
  save r := ⟨r, none, false⟩
  label := .borrow
  stop := .finish

def jump (label : Label Λ) : Code Γ Λ σ :=
  .load (fun r => { r with digit := none }) (.goto fun _ => label)

def readBit (slot : Slot K) (read : Alphabet Γ slot → Bool) (next : Code Γ Λ σ) : Code Γ Λ σ :=
  .pop slot (fun r bit => { r with digit := bit.map read }) next

def reject : Code Γ Λ σ := .load (fun r => { r with digit := none, rejected := true }) .halt

/-- A borrow starts before choosing the next simulated instruction.
The scratch stack restores the traversed prefix at its original width. -/
def instructions (program : Choice → Λ → TM2.Stmt Γ Λ σ) (choice : Option Choice) :
    Label Λ → Code Γ Λ σ
  | .borrow l =>
    readBit .fuel id (.branch (·.digit == some true) (.push .fuel (fun _ => false) (jump (.restore l)))
      (.branch (·.digit.isSome) (.push .scratch (fun _ => true) (jump (.borrow l))) reject))
  | .restore l =>
    readBit .scratch id (.branch (·.digit.isSome) (.push .fuel (fun _ => true) (jump (.restore l)))
      (jump (.execute l)))
  | .execute l =>
    match choice with
    | some c => StackPhaseLink.code embed (program c l)
    | none => reject
  | .finish => .halt

section
variable [DecidableEq K]

def step (program : Choice → Λ → TM2.Stmt Γ Λ σ) (choice : Option Choice) : Cfg Γ Λ σ → Option (Cfg Γ Λ σ) :=
  TM2.step (instructions program choice)

end

def tapes (source : Tapes Γ) (fuel scratch : List Bool) : ∀ k, List (Alphabet Γ k)
  | .base k => source k
  | .fuel => fuel
  | .scratch => scratch

def config (label : Option (Label Λ)) (r : σ) (source : Tapes Γ) (fuel scratch : List Bool)
    (rejected : Bool := false) : Cfg Γ Λ σ :=
  ⟨label, ⟨r, none, rejected⟩, tapes source fuel scratch⟩

def ready (c : TM2.Cfg Γ Λ σ) (fuel : List Bool) : Cfg Γ Λ σ :=
  config (c.l.map .borrow) c.var c.stk fuel []

def finishCost (width : Nat) : Nat := 2 * width + 3

/-- Every nondeterministic choice follows the same control-only prefix. -/
inductive UniformRun {S Choice : Type} (transition : Choice → S → Option S) : S → Nat → S → Prop
  | refl (s : S) : UniformRun transition s 0 s
  | step {a b c : S} {time : Nat}
      (first : ∀ choice, transition choice a = some b)
      (rest : UniformRun transition b time c) : UniformRun transition a (time + 1) c

end NPOracle.ClockedTM2Budget.Machine
