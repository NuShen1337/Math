import Theoretical.Hierarchy.Toda.TodaSharpModel
import Theoretical.Machines.BitOracle.BitOracleReplaceModel

namespace NPOracle.CountReplay

open Turing

inductive Control (L : Type) where
  | main (l : L)
  | take (l : L)
  | restore (l : L)
  | erase (l : L)
  | more (l : L)
  | digit (l : L)
  | clear (l : L)
  | trim (l : L)
  | finish
  deriving Fintype

variable (M : BitValueOracleTime.Machine)

abbrev Stack := M.K ⊕ Bool
abbrev Alphabet : Stack M → Type
  | .inl k => M.Γ k
  | .inr _ => Bool
abbrev Label := Control M.Λ
abbrev Reg := M.σ × Option Bool
abbrev Tapes := ∀ k : Stack M, List (Alphabet M k)
abbrev Work := ∀ k, List (M.Γ k)
abbrev Code := TM2.Stmt (Alphabet M) (Label M) (Reg M)
abbrev Cfg := TM2.Cfg (Alphabet M) (Label M) (Reg M)

instance : DecidableEq (Stack M) :=
  letI := M.kDecidableEq
  inferInstanceAs (DecidableEq (M.K ⊕ Bool))

def phase : StackPhaseLink.Phase M.Γ M.Λ M.σ (Alphabet M) (Label M) (Reg M) where
  slot := .inl
  alphabet _ := rfl
  load := Prod.fst
  save v := (v,none)
  label := .main
  stop := .finish

def go (l : Label M) : Code M := .load (fun r => (r.1,none)) (.goto fun _ => l)

def calls : Label M → Bool
  | .more _ | .digit _ => true
  | _ => false

/-- Snapshot the query before erasing the reply stack. This also handles
a machine that uses the same physical stack for both ports. -/
def instructions : Label M → Code M
  | .main l => if M.calls l then go M (.take l) else StackPhaseLink.code (phase M) (M.m l)
  | .take l => .pop (.inl M.queryStack) (fun r b => (r.1,b.map M.queryAlphabet))
      (.branch (fun r => r.2.isSome)
        (.push (.inr false) (fun r => r.2.getD false) (go M (.take l))) (go M (.restore l)))
  | .restore l => .pop (.inr false) (fun r b => (r.1,b))
      (.branch (fun r => r.2.isSome)
        (.push (.inl M.queryStack) (fun r => M.queryAlphabet.symm (r.2.getD false))
          (.push (.inr true) (fun r => r.2.getD false) (go M (.restore l)))) (go M (.erase l)))
  | .erase l => .pop (.inl M.replyStack) (fun r b => (r.1,b.map M.replyAlphabet))
      (.branch (fun r => r.2.isSome) (go M (.erase l))
        (.push (.inr true) (fun _ => false) (.push (.inr true) (fun _ => true) (go M (.more l)))))
  | .clear l => .pop (.inr true) (fun r b => (r.1,b))
      (.branch (fun r => r.2.isSome) (go M (.clear l)) (go M (.trim l)))
  | .trim l => .peek (.inl M.replyStack) (fun r b => (r.1,b.map M.replyAlphabet))
      (.branch (fun r => r.2 == some false)
        (.pop (.inl M.replyStack) (fun r _ => r) (go M (.trim l)))
        (.load (fun r => (r.1,none)) (StackPhaseLink.code (phase M) (M.resume l))))
  | _ => .halt

/-- The first flag requests a width test. After a successful test the
machine switches the flag, reads a digit and extends the unary index. -/
def resume : Label M → Bool → Code M
  | .more l, true => .pop (.inr true) (fun r _ => r)
      (.push (.inr true) (fun _ => false) (go M (.digit l)))
  | .more l, false => go M (.clear l)
  | .digit l, b => .push (.inl M.replyStack) (fun _ => M.replyAlphabet.symm b)
      (.pop (.inr true) (fun r _ => r)
        (.push (.inr true) (fun _ => true) (.push (.inr true) (fun _ => true) (go M (.more l)))))
  | _, _ => .halt

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin in
def machine : BitOracleTime.Machine where
  base := {
    K := Stack M
    Γ := Alphabet M
    Λ := Label M
    σ := Reg M
    k₀ := .inl M.k₀
    k₁ := .inl M.k₁
    main := .main M.main
    initialState := (M.initialState,none)
    Γk₀Fin := M.Γk₀Fin
    m := instructions M }
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet
  queryStack := .inr true
  queryAlphabet := Equiv.refl Bool
  calls := calls M
  resume := resume M

def bank (w : Work M) (buf q : List Bool) : Tapes M
  | .inl k => w k
  | .inr false => buf
  | .inr true => q

def image (c : M.Config) : Cfg M :=
  ⟨some (c.l.elim .finish .main),(c.var,none),bank M c.stk [] []⟩

def stage (l : Label M) (v : M.σ) (w : Work M) (buf q : List Bool) : Cfg M :=
  ⟨some l,(v,none),bank M w buf q⟩

end NPOracle.CountReplay
