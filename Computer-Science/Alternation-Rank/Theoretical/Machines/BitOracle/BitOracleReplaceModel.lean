import Theoretical.Machines.BitOracle.BitValueOracleTimeModel
import Theoretical.Machines.BitOracle.BitMachineComposeModel

namespace NPOracle.BitOracleReplace

open Turing

abbrev Source := BitOracleTime.Machine
abbrev Query := BitValueOracleTime.Machine
abbrev Slot (M : Source) (Q : Query) := BitMachineCompose.Slot M.base Q.toFinTM2
abbrev Alphabet (M : Source) (Q : Query) := BitMachineCompose.Alphabet M.base Q.toFinTM2
abbrev Register (M : Source) (Q : Query) := BitMachineCompose.Register M.base Q.toFinTM2

inductive Label (L S J : Type) where
  | main (l : L)
  | take (l : L) (r : S)
  | restore (l : L) (r : S)
  | query (l : L) (r : S) (q : J)
  | answer (l : L) (r : S)
  | finish
  deriving Fintype

abbrev Labels (M : Source) (Q : Query) := Label M.base.Λ M.base.σ Q.Λ
abbrev Cfg (M : Source) (Q : Query) := TM2.Cfg (Alphabet M Q) (Labels M Q) (Register M Q)
abbrev Code (M : Source) (Q : Query) := TM2.Stmt (Alphabet M Q) (Labels M Q) (Register M Q)

def mainPhase (M : Source) (Q : Query) :
    StackPhaseLink.Phase M.base.Γ M.base.Λ M.base.σ (Alphabet M Q) (Labels M Q) (Register M Q) where
  slot := .inl
  alphabet _ := rfl
  load := Sum.elim id (fun _ => M.base.initialState)
  save := .inl
  label := .main
  stop := .finish

def queryPhase (M : Source) (Q : Query) (l : M.base.Λ) (r : M.base.σ) :
    StackPhaseLink.Phase Q.Γ Q.Λ Q.σ (Alphabet M Q) (Labels M Q) (Register M Q) where
  slot k := .inr (some k)
  alphabet _ := rfl
  load := Sum.elim (fun _ => Q.initialState) (Sum.elim id (fun _ => Q.initialState))
  save q := .inr (.inl q)
  label := .query l r
  stop := .answer l r

def jump {M : Source} {Q : Query} (label : Labels M Q) : Code M Q :=
  .load (fun _ => .inr (.inr none)) (.goto fun _ => label)

def instructions (M : Source) (Q : Query) : Labels M Q → Code M Q
  | .main l =>
    if M.calls l then
      .goto fun t => .take l ((mainPhase M Q).load t)
    else StackPhaseLink.code (mainPhase M Q) (M.base.m l)
  | .take l r =>
    .pop (.inl M.queryStack) (fun _ v => .inr (.inr (v.map M.queryAlphabet)))
      (.branch (fun t => (BitMachineCompose.digit t).isSome)
        (.push (.inr none) (fun t => (BitMachineCompose.digit t).getD false) (jump (.take l r)))
        (jump (.restore l r)))
  | .restore l r =>
    .pop (.inr none) (fun _ v => .inr (.inr v))
      (.branch (fun t => (BitMachineCompose.digit t).isSome)
        (.push (.inl M.queryStack) (fun t => M.queryAlphabet.symm ((BitMachineCompose.digit t).getD false))
          (.push (.inr (some Q.k₀)) (fun t => Q.inputAlphabet.symm ((BitMachineCompose.digit t).getD false))
            (jump (.restore l r))))
        (.load (fun _ => .inr (.inl Q.initialState)) (.goto fun _ => .query l r Q.main)))
  | .query l r q => StackPhaseLink.code (queryPhase M Q l r) (Q.m q)
  | .answer l r =>
    .pop (.inr (some Q.k₁)) (fun _ v => .inr (.inr (v.map Q.outputAlphabet)))
      (.branch (fun t => (BitMachineCompose.digit t).getD false)
        (.load (fun _ => .inl r) (StackPhaseLink.code (mainPhase M Q) (M.resume l true)))
        (.load (fun _ => .inl r) (StackPhaseLink.code (mainPhase M Q) (M.resume l false))))
  | .finish => .halt

def calls (Q : Query) {L S : Type} : Label L S Q.Λ → Bool
  | .query _ _ q => Q.calls q
  | _ => false

def resume (M : Source) (Q : Query) : Labels M Q → Code M Q
  | .query l r q => StackPhaseLink.code (queryPhase M Q l r) (Q.resume q)
  | _ => .halt

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin in
abbrev machine (M : Source) (Q : Query) : Query where
  K := Slot M Q
  k₀ := .inl M.base.k₀
  k₁ := .inl M.base.k₁
  Γ := Alphabet M Q
  Λ := Labels M Q
  main := .main M.base.main
  σ := Register M Q
  initialState := .inl M.base.initialState
  Γk₀Fin := M.base.Γk₀Fin
  m := instructions M Q
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet
  queryStack := .inr (some Q.queryStack)
  queryAlphabet := Q.queryAlphabet
  replyStack := .inr (some Q.replyStack)
  replyAlphabet := Q.replyAlphabet
  calls := calls Q
  resume := resume M Q

noncomputable def mainImage (M : Source) (Q : Query) : M.base.Cfg → Cfg M Q :=
  StackPhaseLink.image (mainPhase M Q) (fun _ => [])

def frozen (M : Source) (Q : Query) (t : ∀ k, List (M.base.Γ k)) : ∀ k, List (Alphabet M Q k)
  | .inl k => t k
  | .inr _ => []

noncomputable def queryImage (M : Source) (Q : Query) (l : M.base.Λ) (r : M.base.σ)
    (t : ∀ k, List (M.base.Γ k)) : Q.Config → Cfg M Q :=
  StackPhaseLink.image (queryPhase M Q l r) (frozen M Q t)

def bridgeTapes (M : Source) (Q : Query) (t : ∀ k, List (M.base.Γ k))
    (src : List (M.base.Γ M.queryStack)) (scratch : List Bool) (dst : List (Q.Γ Q.k₀)) :
    ∀ k, List (Alphabet M Q k)
  | .inl k => let _ := M.base.kDecidableEq; Function.update t M.queryStack src k
  | .inr none => scratch
  | .inr (some k) => (initList Q.toFinTM2 dst).stk k

def bridge (M : Source) (Q : Query) (l : Labels M Q) (t : ∀ k, List (M.base.Γ k))
    (src : List (M.base.Γ M.queryStack)) (scratch : List Bool) (dst : List (Q.Γ Q.k₀)) : Cfg M Q :=
  ⟨some l,.inr (.inr none),bridgeTapes M Q t src scratch dst⟩

end NPOracle.BitOracleReplace
