import Theoretical.Machines.BitOracle.BitOracleRepeatModel

namespace NPOracle.BitOracleFinite

open Turing StateTransition Polynomial BitOracleTime BitOracleReplay BitOracleRepeat

noncomputable section

variable (M : Machine) (L : List Bool → Prop) (cut : Nat)

/-- Below the cutoff, the given machine need not even halt. -/
def EventuallyBPPWithSAT : Prop :=
  ∃ (bound : Nat) (A : Machine) (coins time : Polynomial Nat), ∀ word : List Bool, bound ≤ word.length →
    ∃ out : Transcript (coins.eval word.length) → Bool,
      (∀ tape, DecidesOn A RawSATBatch.answerBit (RawSATBatch.beforeInput word tape)
        (time.eval word.length) (out tape)) ∧
      3 * eventCount (Transcript (coins.eval word.length)) (fun t => out t ≠ characteristic L word) ≤
        Fintype.card (Transcript (coins.eval word.length))

/-- The query list can depend on the input and tape, but must work for
every oracle. This requirement only applies above the cutoff. -/
def EventuallyBatch : Prop :=
  ∃ (bound : Nat) (A : Machine) (coins time : Polynomial Nat), ∀ word : List Bool, bound ≤ word.length →
    ∃ (qs : Transcript (coins.eval word.length) → List (List Bool))
      (out : (List Bool → Bool) → Transcript (coins.eval word.length) → Bool),
      (∀ O tape, Reports A O (RawSATBatch.beforeInput word tape) (time.eval word.length) (qs tape) (out O tape)) ∧
      3 * eventCount (Transcript (coins.eval word.length))
        (fun t => out RawSATBatch.answerBit t ≠ characteristic L word) ≤ Fintype.card (Transcript (coins.eval word.length))

abbrev Stack := Option M.base.K
abbrev Alphabet : Stack M → Type
  | none => Bool
  | some k => M.base.Γ k
abbrev Label := Bool ⊕ M.base.Λ
abbrev Reg := M.base.σ × Bool
abbrev Code := TM2.Stmt (Alphabet M) (Label M) (Reg M)
abbrev Cfg := TM2.Cfg (Alphabet M) (Label M) (Reg M)
abbrev Tapes := ∀ k : Stack M, List (Alphabet M k)

def phase : StackPhaseLink.Phase M.base.Γ M.base.Λ M.base.σ (Alphabet M) (Label M) (Reg M) where
  slot := some
  alphabet _ := rfl
  label := .inr
  stop := .inl true
  load := Prod.fst
  save v := (v,false)

def readBit (y n : Code M) : Code M :=
  .pop (some M.base.k₀) (fun r b => (r.1,(b.map M.inputAlphabet).getD false)) (.branch Prod.snd y n)

/-- The lookup tree is finite syntax. Its leaves contain fixed Boolean
constants, so the short-input branch makes no oracle calls. -/
def lookup : Nat → List Bool → Code M
  | 0, rev => .push none (fun _ => characteristic L rev.reverse) .halt
  | n+1, rev => readBit M (lookup n (true::rev)) (lookup n (false::rev))

def putBack : Nat → Code M
  | 0 => .load (fun _ => (M.base.initialState,false)) (.goto fun _ => .inr M.base.main)
  | n+1 => .push (some M.base.k₀) (fun _ => M.inputAlphabet.symm true) (putBack n)

def inspect : Nat → Nat → Code M
  | 0, read => putBack M read
  | left+1, read => readBit M (inspect left (read+1)) (lookup M L read [])

def instructions : Label M → Code M
  | .inl false => inspect M L cut 0
  | .inl true => .peek (some M.base.k₁) (fun r b => (r.1,(b.map M.outputAlphabet).getD false))
      (.push none Prod.snd .halt)
  | .inr l => StackPhaseLink.code (phase M) (M.base.m l)

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin in
def machine : Machine where
  base := {
    K := Stack M
    Γ := Alphabet M
    Λ := Label M
    σ := Reg M
    k₀ := some M.base.k₀
    k₁ := none
    main := .inl false
    initialState := (M.base.initialState,false)
    Γk₀Fin := M.base.Γk₀Fin
    m := instructions M L cut
  }
  inputAlphabet := M.inputAlphabet
  outputAlphabet := Equiv.refl Bool
  queryStack := some M.queryStack
  queryAlphabet := M.queryAlphabet
  calls := Sum.elim (fun _ => false) M.calls
  resume := Sum.elim (fun _ _ => .halt) (fun l b => StackPhaseLink.code (phase M) (M.resume l b))

end

end NPOracle.BitOracleFinite
