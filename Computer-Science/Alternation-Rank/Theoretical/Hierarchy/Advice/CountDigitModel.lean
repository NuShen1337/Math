import Theoretical.Machines.BitOracle.BitOracleCountModel


namespace NPOracle.CountDigit

open Turing BitOracleTime BitOracleReplay

inductive Control where
  | read | reverse | skip
  deriving DecidableEq

instance : Fintype Control := Fintype.ofList [.read,.reverse,.skip]
  (by intro j; cases j <;> simp)

variable (M : Machine)

abbrev Stack := M.base.K ⊕ Bool
abbrev Alphabet : Stack M → Type
  | .inl k => M.base.Γ k
  | .inr _ => Bool
abbrev Label := Control ⊕ M.base.Λ
abbrev Reg := M.base.σ × Option Bool
abbrev Tapes := ∀ k : Stack M, List (Alphabet M k)
abbrev Work := ∀ k, List (M.base.Γ k)
abbrev Code := TM2.Stmt (Alphabet M) (Label M) (Reg M)
abbrev Cfg := TM2.Cfg (Alphabet M) (Label M) (Reg M)

instance : DecidableEq (Stack M) :=
  letI := M.base.kDecidableEq
  inferInstanceAs (DecidableEq (M.base.K ⊕ Bool))

def phase : StackPhaseLink.Phase M.base.Γ M.base.Λ M.base.σ (Alphabet M) (Label M) (Reg M) where
  slot := .inl
  alphabet _ := rfl
  load := Prod.fst
  save v := (v,none)
  label := .inr
  stop := .inl .reverse

def go (l : Label M) : Code M := .load (fun r => (r.1,none)) (.goto fun _ => l)

def digit (r : Reg M) := r.2.getD false

/-- Save the unary index, run the original machine, and read the result
from the low end. Missing digits, including those of zero, are false. -/
def control : Control → Code M
  | .read => .pop (.inl M.base.k₀) (fun r x => (r.1,x.map M.inputAlphabet))
      (.branch (digit M) (.push (.inr false) (fun _ => true) (go M (.inl .read)))
        (go M (.inr M.base.main)))
  | .reverse => .pop (.inl M.base.k₁) (fun r x => (r.1,x.map M.outputAlphabet))
      (.branch (fun r => r.2.isSome) (.push (.inr true) (digit M) (go M (.inl .reverse)))
        (go M (.inl .skip)))
  | .skip => .pop (.inr false) (fun r x => (r.1,x))
      (.branch (fun r => r.2.isSome)
        (.pop (.inr true) (fun r _ => r) (go M (.inl .skip)))
        (.peek (.inr true) (fun r x => (r.1,x)) (.push (.inr false) (digit M) .halt)))

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin in
def machine : Machine where
  base := {
    K := Stack M
    Γ := Alphabet M
    Λ := Label M
    σ := Reg M
    k₀ := .inl M.base.k₀
    k₁ := .inr false
    main := .inl .read
    initialState := (M.base.initialState,none)
    Γk₀Fin := M.base.Γk₀Fin
    m := Sum.elim (control M) (fun l => StackPhaseLink.code (phase M) (M.base.m l)) }
  inputAlphabet := M.inputAlphabet
  outputAlphabet := Equiv.refl Bool
  queryStack := .inl M.queryStack
  queryAlphabet := M.queryAlphabet
  calls := Sum.elim (fun _ => false) M.calls
  resume := Sum.elim (fun _ _ => .halt) (fun l b => StackPhaseLink.code (phase M) (M.resume l b))

def bank (w : Work M) (idx rev : List Bool) : Tapes M
  | .inl k => w k
  | .inr false => idx
  | .inr true => rev

def image (i : Nat) (c : M.base.Cfg) : Cfg M :=
  ⟨some (c.l.elim (.inl .reverse) .inr),(c.var,none),bank M c.stk (List.replicate i true) []⟩

def stage (l : Control) (v : M.base.σ) (w : Work M) (i : Nat) (rev : List Bool) : Cfg M :=
  ⟨some (.inl l),(v,none),bank M w (List.replicate i true) rev⟩


end NPOracle.CountDigit
