import Theoretical.Hierarchy.Advice.PrefixTesterModel
import Theoretical.Machines.BitOracle.BitQuerySubstitutionModel

namespace NPOracle.PrefixSearch.Loop

open Turing BitOracleTime ThresholdEncoding
open BitOracleRepeat (slots growth)

/-- The count and the fixed part of every call are supplied once.
Only the unary separator and the certificate suffix change during search. -/
def packet (n : Nat) (front coins : List Bool) :=
  unary n ++ unary front.length ++ front ++ coins

def header (R : Task) (w : List Bool) :=
  unary (R.size w) ++ unary w.length ++ w

inductive Aux where
  | source | front | todo | chosen | scratch | output
  deriving DecidableEq

instance : Fintype Aux := Fintype.ofList [.source,.front,.todo,.chosen,.scratch,.output]
  (by intro i; cases i <;> simp)

inductive Control where
  | count | size | hold | next
  | coins | restoreCoins | suffix | restoreSuffix
  | pad | restorePad | prepend | rebuild | vote
  | discard | collect | emit | finish
  deriving DecidableEq

instance : Fintype Control := Fintype.ofList
  [.count,.size,.hold,.next,.coins,.restoreCoins,.suffix,.restoreSuffix,.pad,.restorePad,.prepend,
    .rebuild,.vote,.discard,.collect,.emit,.finish] (by intro i; cases i <;> simp)

noncomputable section

variable (M : Machine)

abbrev Stack := M.base.K ⊕ Aux
instance : DecidableEq (Stack M) :=
  letI := M.base.kDecidableEq
  inferInstanceAs (DecidableEq (M.base.K ⊕ Aux))

abbrev Alphabet : Stack M → Type
  | .inl k => M.base.Γ k
  | .inr _ => Bool

abbrev Label := Control ⊕ (M.base.Λ ⊕ StackClearTM.Label (slots M))
abbrev Register := M.base.σ ⊕ (Bool × Option Bool)
abbrev Code := TM2.Stmt (Alphabet M) (Label M) (Register M)
abbrev Cfg := TM2.Cfg (Alphabet M) (Label M) (Register M)
abbrev Tapes := (k : Stack M) → List (Alphabet M k)
abbrev Work := (k : M.base.K) → List (M.base.Γ k)
abbrev Phase {K : Type} (Γ : K → Type) (Q S : Type) :=
  StackPhaseLink.Phase Γ Q S (Alphabet M) (Label M) (Register M)

def localReg : Register M → Bool × Option Bool := Sum.elim (fun _ => (false,none)) id

def workPhase : Phase M M.base.Γ M.base.Λ M.base.σ where
  slot := .inl
  alphabet _ := rfl
  load := Sum.elim id (fun _ => M.base.initialState)
  save := .inl
  label l := .inr (.inl l)
  stop := .inl .vote

def clearPhase : Phase M M.base.Γ (StackClearTM.Label (slots M)) Bool where
  slot := .inl
  alphabet _ := rfl
  load r := (localReg M r).1
  save b := .inr (b,none)
  label l := .inr (.inr l)
  stop := .inl .next

def go (l : Control) : Code M := .load (fun _ => .inr (false,none)) (.goto fun _ => .inl l)

def bit (r : Register M) := (localReg M r).2.getD false

def pop (k : Aux) (y n : Code M) : Code M :=
  .pop (.inr k) (fun _ b => .inr (false,b)) (.branch (fun r => (localReg M r).2.isSome) y n)

def move (k : Aux) (l : Control) : Code M := .push (.inr k) (bit M) (go M l)

def write (f : Register M → Bool) (next : Code M) : Code M :=
  .push (.inl M.base.k₀) (fun r => M.inputAlphabet.symm (f r)) next

def control : Control → Code M
  | .count => pop M .source (.branch (bit M) (move M .todo .count) (go M .size)) .halt
  | .size => pop M .source (.branch (bit M) (move M .scratch .size) (go M .hold)) .halt
  | .hold => pop M .scratch (pop M .source (move M .front .hold) .halt) (go M .next)
  | .next => pop M .todo (go M .coins) (go M .discard)
  | .coins => pop M .source (move M .scratch .coins) (go M .restoreCoins)
  | .restoreCoins => pop M .scratch (write M (bit M) (move M .source .restoreCoins)) (go M .suffix)
  | .suffix => pop M .chosen (move M .scratch .suffix) (go M .restoreSuffix)
  | .restoreSuffix => pop M .scratch (write M (bit M) (move M .chosen .restoreSuffix))
      (write M (fun _ => false) (go M .pad))
  | .pad => pop M .todo (write M (bit M) (move M .scratch .pad)) (go M .restorePad)
  | .restorePad => pop M .scratch (move M .todo .restorePad) (go M .prepend)
  | .prepend => pop M .front (write M (bit M) (move M .scratch .prepend)) (go M .rebuild)
  | .rebuild => pop M .scratch (move M .front .rebuild)
      (.load (fun _ => .inl M.base.initialState) (.goto fun _ => .inr (.inl M.base.main)))
  | .vote => .peek (.inl M.base.k₁) (fun _ v => .inr (false,v.map M.outputAlphabet))
      (.push (.inr .chosen) (fun r => !bit M r)
        (.load (fun _ => .inr (false,none)) (.goto fun _ => (clearPhase M).label 0)))
  | .discard => pop M .source (go M .discard) (go M .collect)
  | .collect => pop M .chosen (move M .scratch .collect) (go M .emit)
  | .emit => pop M .scratch (move M .output .emit) (go M .finish)
  | .finish => pop M .front (move M .output .finish) .halt

def instructions : Label M → Code M
  | .inl l => control M l
  | .inr (.inl l) => StackPhaseLink.code (workPhase M) (M.base.m l)
  | .inr (.inr l) => StackPhaseLink.code (clearPhase M) (StackClearTM.instructions (slots M) l)

def calls : Label M → Bool
  | .inr (.inl l) => M.calls l
  | _ => false

def resume : Label M → Bool → Code M
  | .inr (.inl l), b => StackPhaseLink.code (workPhase M) (M.resume l b)
  | _, _ => .halt

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin in
def machine : Machine where
  base := {
    K := Stack M
    Γ := Alphabet M
    Λ := Label M
    σ := Register M
    k₀ := .inr .source
    k₁ := .inr .output
    main := .inl .count
    initialState := .inr (false,none)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := instructions M
  }
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  queryStack := .inl M.queryStack
  queryAlphabet := M.queryAlphabet
  calls := calls M
  resume := resume M

def passTime (f n c time : Nat) :=
  2 * (f+n+c) + 9 + time + ((slots M).length * (f+n+c + time * growth M + 1) + 1)

def totalTime (f n c time : Nat) :=
  n + 2*f + 3 + n * passTime M f n c time + (c + 1 + (2*n + f + 4))

end

end NPOracle.PrefixSearch.Loop
