import Theoretical.Machines.BitOracle.BitOracleTimeModel
import Theoretical.Machines.Core.StackCopyTMModel
import Theoretical.Machines.Core.StackPhaseLink
import Mathlib.Tactic.DeriveFintype

namespace NPOracle.BitOracleAppendInput

open Turing

inductive Extra where
  | source | scratch
  deriving DecidableEq

instance : Fintype Extra := Fintype.ofList [.source, .scratch] (by intro k; cases k <;> simp)

abbrev Slot (A B : FinTM2) := Extra ⊕ A.K ⊕ B.K

abbrev Alphabet (A B : FinTM2) : Slot A B → Type
  | .inl _ => Bool
  | .inr (.inl k) => A.Γ k
  | .inr (.inr k) => B.Γ k

abbrev Register (A B : FinTM2) := Option Bool ⊕ A.σ ⊕ B.σ

inductive Label (A B : Type) where
  | duplicate (l : StackCopyTM.Label) | oracle (l : A)
  | reply (l : StackCopyTM.Label) | prepend (l : StackCopyTM.Label)
  | post (l : B)
  | enterOracle | enterReply | enterPrepend | enterPost | finish
  deriving Fintype

abbrev Code (A B : FinTM2) := TM2.Stmt (Alphabet A B) (Label A.Λ B.Λ) (Register A B)
abbrev Cfg (A B : FinTM2) := TM2.Cfg (Alphabet A B) (Label A.Λ B.Λ) (Register A B)

def oraclePhase (A B : FinTM2) : StackPhaseLink.Phase A.Γ A.Λ A.σ (Alphabet A B) (Label A.Λ B.Λ) (Register A B) where
  slot k := .inr (.inl k)
  alphabet _ := rfl
  load := Sum.elim (fun _ => A.initialState) (Sum.elim id (fun _ => A.initialState))
  save s := .inr (.inl s)
  label := .oracle
  stop := .enterReply

def postPhase (A B : FinTM2) : StackPhaseLink.Phase B.Γ B.Λ B.σ (Alphabet A B) (Label A.Λ B.Λ) (Register A B) where
  slot k := .inr (.inr k)
  alphabet _ := rfl
  load := Sum.elim (fun _ => B.initialState) (Sum.elim (fun _ => B.initialState) id)
  save s := .inr (.inr s)
  label := .post
  stop := .finish

abbrev CopyPhase (A B : FinTM2) :=
  StackPhaseLink.Phase (StackCopyTM.Alphabet Bool) StackCopyTM.Label (Option Bool) (Alphabet A B) (Label A.Λ B.Λ) (Register A B)

def copyPhase (A B : FinTM2) (src dst : Slot A B) (srcBool : Bool = Alphabet A B src)
    (dstBool : Bool = Alphabet A B dst) (label : StackCopyTM.Label → Label A.Λ B.Λ) (stop : Label A.Λ B.Λ) : CopyPhase A B where
  slot
    | .source => src
    | .scratch => .inl .scratch
    | .target => dst
  alphabet
    | .source => srcBool
    | .scratch => rfl
    | .target => dstBool
  load := Sum.elim id (fun _ => none)
  save := .inl
  label := label
  stop := stop

def duplicatePhase (A B : FinTM2) (input : A.Γ A.k₀ = Bool) : CopyPhase A B :=
  copyPhase A B (.inl .source) (.inr (.inl A.k₀)) rfl input.symm .duplicate .enterOracle

def replyPhase (A B : FinTM2) (output : A.Γ A.k₁ = Bool) (input : B.Γ B.k₀ = Bool) : CopyPhase A B :=
  copyPhase A B (.inr (.inl A.k₁)) (.inr (.inr B.k₀)) output.symm input.symm .reply .enterPrepend

def prependPhase (A B : FinTM2) (input : B.Γ B.k₀ = Bool) : CopyPhase A B :=
  copyPhase A B (.inl .source) (.inr (.inr B.k₀)) rfl input.symm .prepend .enterPost

def jump {A B : FinTM2} (register : Register A B) (label : Label A.Λ B.Λ) : Code A B :=
  .load (fun _ => register) (.goto fun _ => label)

def instructions (A B : FinTM2) (input : A.Γ A.k₀ = Bool) (output : A.Γ A.k₁ = Bool)
    (postInput : B.Γ B.k₀ = Bool) : Label A.Λ B.Λ → Code A B
  | .duplicate l => StackPhaseLink.code (duplicatePhase A B input) (StackCopyTM.instructions l)
  | .oracle l => StackPhaseLink.code (oraclePhase A B) (A.m l)
  | .reply l => StackPhaseLink.code (replyPhase A B output postInput) (StackCopyTM.instructions l)
  | .prepend l => StackPhaseLink.code (prependPhase A B postInput) (StackCopyTM.instructions l)
  | .post l => StackPhaseLink.code (postPhase A B) (B.m l)
  | .enterOracle => jump (.inr (.inl A.initialState)) (.oracle A.main)
  | .enterReply => jump (.inl none) (.reply .save)
  | .enterPrepend => jump (.inl none) (.prepend .save)
  | .enterPost => jump (.inr (.inr B.initialState)) (.post B.main)
  | .finish => .load (fun _ => .inl none) .halt

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin in
abbrev base (A B : FinTM2) (input : A.Γ A.k₀ = Bool) (output : A.Γ A.k₁ = Bool) (postInput : B.Γ B.k₀ = Bool) : FinTM2 where
  K := Slot A B
  k₀ := .inl .source
  k₁ := .inr (.inr B.k₁)
  Γ := Alphabet A B
  Λ := Label A.Λ B.Λ
  main := .duplicate .save
  σ := Register A B
  initialState := .inl none
  m := instructions A B input output postInput

def calls (A : BitOracleTime.Machine) {L : Type} : Label A.base.Λ L → Bool
  | .oracle l => A.calls l
  | _ => false

def resume (A : BitOracleTime.Machine) (B : FinTM2) : Label A.base.Λ B.Λ → Bool → Code A.base B
  | .oracle l, answer => StackPhaseLink.code (oraclePhase A.base B) (A.resume l answer)
  | _, _ => .halt

/-- Duplicate the full initial word, run the oracle phase on one copy,
then supply the retained word followed by the oracle replies to the
deterministic postprocessor. The only oracle instructions belong to A. -/
def machine (A : BitOracleTime.Machine) (B : FinTM2) (input : A.base.Γ A.base.k₀ = Bool)
    (output : A.base.Γ A.base.k₁ = Bool) (postInput : B.Γ B.k₀ = Bool) (postOutput : B.Γ B.k₁ ≃ Bool) :
    BitOracleTime.Machine where
  base := base A.base B input output postInput
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := postOutput
  queryStack := .inr (.inl A.queryStack)
  queryAlphabet := A.queryAlphabet
  calls := calls A
  resume := resume A B

end NPOracle.BitOracleAppendInput
