import Theoretical.Machines.BitOracle.BitOracleReplayModel
import Theoretical.Machines.Core.StackClearTMModel
import Theoretical.Machines.Core.UnaryScheduleTMModel
import Theoretical.Hierarchy.Advice.UnframedMajorityTMModel
import Theoretical.Machines.Core.StackRunSizeModel
import Mathlib.Tactic.DeriveFintype

namespace NPOracle.BitOracleRepeat

open Turing BitOracleTime Polynomial

noncomputable section

inductive Control where
  | header | body | next | coins | restore | prepend | rebuild | vote | finish
  deriving DecidableEq

instance : Fintype Control := Fintype.ofList
  [.header,.body,.next,.coins,.restore,.prepend,.rebuild,.vote,.finish] (by intro l; cases l <;> simp)

inductive Aux where
  | source | front | scratch
  deriving DecidableEq

instance : Fintype Aux := Fintype.ofList [.source,.front,.scratch] (by intro k; cases k <;> simp)

variable (M : Machine) (width copies : Polynomial Nat)

open StateTransition BitOracleReplay in
def DecidesOn (O : List Bool → Bool) (input : List Bool) (time : Nat) (b : Bool) :=
  ∃ c : M.base.Cfg, Nonempty (EvalsToInTime (M.step O) (initial M input) (some c) time) ∧
    c.l = none ∧ (c.stk M.base.k₁).map M.outputAlphabet = [b]

open BitOracleReplay in
def Reports (A : Machine) (oracle : List Bool → Bool) (input : List Bool) (time : Nat)
    (qs : List (List Bool)) (b : Bool) :=
  ∃ c : A.base.Cfg, TraceWithin (A.step oracle) A.queryAt (initial A input) c time qs ∧
    c.l = none ∧ (c.stk A.base.k₁).map A.outputAlphabet = [b]

def majorityVote {w m : Nat} (out : Transcript w → Bool) (tapes : Fin m → Transcript w) : Bool :=
  let votes := List.ofFn (fun i => out (tapes i))
  decide (votes.count false < votes.count true)

def AtError (language : List Bool → Prop) (budget : Polynomial Nat) : Prop :=
  ∃ (A : Machine) (coins time : Polynomial Nat), ∀ word : List Bool,
    ∃ output : Transcript (coins.eval word.length) → Bool,
      (∀ tape, DecidesOn A RawSATBatch.answerBit (RawSATBatch.beforeInput word tape)
        (time.eval word.length) (output tape)) ∧
      budget.eval word.length * eventCount (Transcript (coins.eval word.length))
        (fun tape => output tape ≠ characteristic language word) ≤ Fintype.card (Transcript (coins.eval word.length))

def plan (i : Fin 2) := if i = 0 then width else copies

def slots : List M.base.K :=
  letI := M.base.kFin
  Finset.univ.toList

def growth : Nat :=
  letI := M.base.ΛFin
  Finset.univ.sup (fun pair : M.base.Λ × Bool =>
    StackRunSize.pushBound (BitOracleReplay.instruction M pair.1 pair.2))

abbrev Stack := M.base.K ⊕ (Aux ⊕ (UnaryScheduleTM.Stack 2 ⊕ UnframedMajorityTM.Stack))
instance : DecidableEq (Stack M) :=
  letI : DecidableEq M.base.K := M.base.kDecidableEq
  letI : DecidableEq (Aux ⊕ (UnaryScheduleTM.Stack 2 ⊕ UnframedMajorityTM.Stack)) := inferInstance
  inferInstanceAs (DecidableEq (M.base.K ⊕ (Aux ⊕ (UnaryScheduleTM.Stack 2 ⊕ UnframedMajorityTM.Stack))))
abbrev Label := Control ⊕ (M.base.Λ ⊕ (UnaryScheduleTM.Label (plan width copies) ⊕
  (StackClearTM.Label (slots M) ⊕ UnframedMajorityTM.Label)))
abbrev Register := M.base.σ ⊕ (Bool × Option Bool)

abbrev Alphabet : Stack M → Type
  | .inl k => M.base.Γ k
  | .inr (.inr (.inl k)) => UnaryScheduleTM.Alphabet k
  | _ => Bool

abbrev Code := TM2.Stmt (Alphabet M) (Label M width copies) (Register M)
abbrev Cfg := TM2.Cfg (Alphabet M) (Label M width copies) (Register M)
abbrev Tapes := (k : Stack M) → List (Alphabet M k)
abbrev Work := (k : M.base.K) → List (M.base.Γ k)
abbrev aux (k : Aux) : Stack M := .inr (.inl k)
abbrev sched (k : UnaryScheduleTM.Stack 2) : Stack M := .inr (.inr (.inl k))
abbrev counter (i : Fin 2) : Stack M := sched M (.inr (.inr i))
abbrev tally (k : UnframedMajorityTM.Stack) : Stack M := .inr (.inr (.inr k))
abbrev Phase {K : Type} (Γ : K → Type) (Q S : Type) :=
  StackPhaseLink.Phase Γ Q S (Alphabet M) (Label M width copies) (Register M)

def localReg : Register M → Bool × Option Bool := Sum.elim (fun _ => (false,none)) id

def workPhase : Phase M width copies M.base.Γ M.base.Λ M.base.σ where
  slot := .inl
  alphabet _ := rfl
  load := Sum.elim id (fun _ => M.base.initialState)
  save := .inl
  label l := .inr (.inl l)
  stop := .inl .vote

def schedulePhase : Phase M width copies (UnaryScheduleTM.Alphabet (n := 2))
    (UnaryScheduleTM.Label (plan width copies)) (Option Bool) where
  slot := sched M
  alphabet _ := rfl
  load r := (localReg M r).2
  save b := .inr (false,b)
  label l := .inr (.inr (.inl l))
  stop := .inl .next

def clearPhase : Phase M width copies M.base.Γ (StackClearTM.Label (slots M)) Bool where
  slot := .inl
  alphabet _ := rfl
  load r := (localReg M r).1
  save b := .inr (b,none)
  label l := .inr (.inr (.inr (.inl l)))
  stop := .inl .next

def tallyPhase : Phase M width copies UnframedMajorityTM.Alphabet UnframedMajorityTM.Label
    UnframedMajorityTM.Register where
  slot := tally M
  alphabet _ := rfl
  load := localReg M
  save := .inr
  label l := .inr (.inr (.inr (.inr l)))
  stop := .inl .finish

def moveTo (l : Label M width copies) : Code M width copies :=
  .load (fun _ => .inr (false,none)) (.goto fun _ => l)

def bit (r : Register M) := (localReg M r).2.getD false

def pop (k : Aux) (y n : Code M width copies) : Code M width copies :=
  .pop (aux M k) (fun _ b => .inr (false,b)) (.branch (fun r => (localReg M r).2.isSome) y n)

/-- Save the reversed framing prefix once. Each pass consumes exactly one
coin block, restores its width counter and the prefix, runs the oracle
machine, records one vote and clears all of its stacks. -/
def control : Control → Code M width copies
  | .header => pop M width copies .source
      (.branch (bit M)
        (.push (sched M (.inl false)) (fun _ => true) (.push (aux M .scratch) (fun _ => true)
          (.push (aux M .front) (fun _ => true) (moveTo M width copies (.inl .header)))))
        (.push (aux M .front) (fun _ => false) (moveTo M width copies (.inl .body)))) .halt
  | .body => pop M width copies .scratch
      (pop M width copies .source (.push (aux M .front) (bit M) (moveTo M width copies (.inl .body))) .halt)
      (moveTo M width copies ((schedulePhase M width copies).label (.inl false)))
  | .next => .pop (counter M 1) (fun _ v => .inr (v.isSome,none))
      (.branch (fun r => (localReg M r).1) (moveTo M width copies (.inl .coins))
        (moveTo M width copies ((tallyPhase M width copies).label .scan)))
  | .coins => .pop (counter M 0) (fun _ v => .inr (v.isSome,none))
      (.branch (fun r => (localReg M r).1) (pop M width copies .source
        (.push (aux M .scratch) (bit M) (moveTo M width copies (.inl .coins))) .halt)
        (moveTo M width copies (.inl .restore)))
  | .restore => pop M width copies .scratch
      (.push (counter M 0) (fun _ => ()) (.push (.inl M.base.k₀) (fun r => M.inputAlphabet.symm (bit M r))
        (moveTo M width copies (.inl .restore))))
      (moveTo M width copies (.inl .prepend))
  | .prepend => pop M width copies .front
      (.push (aux M .scratch) (bit M) (.push (.inl M.base.k₀) (fun r => M.inputAlphabet.symm (bit M r))
        (moveTo M width copies (.inl .prepend))))
      (moveTo M width copies (.inl .rebuild))
  | .rebuild => pop M width copies .scratch
      (.push (aux M .front) (bit M) (moveTo M width copies (.inl .rebuild)))
      (.load (fun _ => .inl M.base.initialState) (.goto fun _ => .inr (.inl M.base.main)))
  | .vote => .peek (.inl M.base.k₁) (fun _ v => .inr (false,v.map M.outputAlphabet))
      (.push (tally M .input) (bit M) (moveTo M width copies ((clearPhase M width copies).label 0)))
  | .finish => .halt

def instructions : Label M width copies → Code M width copies
  | .inl l => control M width copies l
  | .inr (.inl l) => StackPhaseLink.code (workPhase M width copies) (M.base.m l)
  | .inr (.inr (.inl l)) => StackPhaseLink.code (schedulePhase M width copies)
      (UnaryScheduleTM.instructions (plan width copies) l)
  | .inr (.inr (.inr (.inl l))) => StackPhaseLink.code (clearPhase M width copies)
      (StackClearTM.instructions (slots M) l)
  | .inr (.inr (.inr (.inr l))) => StackPhaseLink.code (tallyPhase M width copies)
      (UnframedMajorityTM.instructions l)

def calls : Label M width copies → Bool
  | .inr (.inl l) => M.calls l
  | _ => false

def resume : Label M width copies → Bool → Code M width copies
  | .inr (.inl l), b => StackPhaseLink.code (workPhase M width copies) (M.resume l b)
  | _, _ => .halt

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin in
def machine : Machine where
  base := {
    K := Stack M
    Γ := Alphabet M
    Λ := Label M width copies
    σ := Register M
    k₀ := aux M .source
    k₁ := tally M .answer
    main := .inl .header
    initialState := .inr (false,none)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := instructions M width copies
  }
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  queryStack := .inl M.queryStack
  queryAlphabet := M.queryAlphabet
  calls := calls M width copies
  resume := resume M width copies

def clock (time : Polynomial Nat) : Polynomial Nat :=
  let front := C 2 * X + C 1
  let clear := C (slots M).length * (front + width + time * C (growth M) + C 1) + C 1
  let round := C 2 * width + C 2 * front + C 6 + time + clear
  front + C 1 + UnaryScheduleTM.timeBound (plan width copies) + copies * round + (C 2 * copies + C 4)

end

end NPOracle.BitOracleRepeat
