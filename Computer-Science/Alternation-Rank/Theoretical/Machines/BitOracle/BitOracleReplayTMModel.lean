import Theoretical.Machines.BitOracle.BitOracleReplayModel
import Theoretical.Machines.Core.StackPhaseLink
import Theoretical.Machines.Core.StackRunSizeModel
import Mathlib.Tactic.DeriveFintype

namespace NPOracle.BitOracleReplayTM

open Turing BitOracleTime BitOracleReplay

inductive Aux where
  | input | count | rev | output
  deriving DecidableEq

instance : Fintype Aux := Fintype.ofList [.input,.count,.rev,.output] (by intro k; cases k <;> simp)

inductive Label (Q : Type) where
  | header | read | restore | simulate (state : Option Q) | dump | write
  deriving Fintype

variable (M : Machine)

abbrev Stack := M.base.K ⊕ Aux
abbrev Alphabet : Stack M → Type
  | .inl k => M.base.Γ k
  | .inr _ => Bool
abbrev Register := M.base.σ × Option Bool
abbrev Code := TM2.Stmt (Alphabet M) (Label M.base.Λ) (Register M)
abbrev Cfg := TM2.Cfg (Alphabet M) (Label M.base.Λ) (Register M)
abbrev Tapes := (k : Stack M) → List (Alphabet M k)
abbrev Work := (k : M.base.K) → List (M.base.Γ k)

def phase : StackPhaseLink.Phase M.base.Γ M.base.Λ M.base.σ (Alphabet M) (Label M.base.Λ) (Register M) where
  slot := .inl
  alphabet _ := rfl
  load := Prod.fst
  save r := (r,none)
  label l := .simulate (some l)
  stop := .simulate none

def clean (q : Code M) : Code M := .load (fun r => (r.1,none)) q
def jump (l : Label M.base.Λ) : Code M := clean M (.goto fun _ => l)
def pop (k : Aux) (q : Code M) : Code M := .pop (.inr k) (fun r b => (r.1,b)) q
def bit (r : Register M) := r.2.getD false

def resume : Option M.base.Λ → Bool → Code M
  | none, _ => jump M (.simulate none)
  | some l, b => clean M (StackPhaseLink.code (phase M) (instruction M l b))

/-- The query generator reads the current query word in forward order.
The other generator always writes one bit, also on inconsistent histories. -/
def finish (decision : Bool) : Code M :=
  if decision then
    .peek (.inl M.base.k₁) (fun r b => (r.1,b.map M.outputAlphabet))
      (.push (.inr .output) (bit M) (clean M .halt))
  else jump M .dump

def instructions (decision : Bool) : Label M.base.Λ → Code M
  | .header => pop M .input (.branch (fun r => r.2 == some true)
      (.push (.inr .count) (fun _ => true) (jump M .header))
      (.branch (fun r => r.2.isSome) (jump M .read) (clean M .halt)))
  | .read => pop M .count (.branch (fun r => r.2.isSome)
      (pop M .input (.branch (fun r => r.2.isSome)
        (.push (.inr .rev) (bit M) (jump M .read)) (clean M .halt)))
      (jump M .restore))
  | .restore => pop M .rev (.branch (fun r => r.2.isSome)
      (.push (.inl M.base.k₀) (fun r => M.inputAlphabet.symm (bit M r)) (jump M .restore))
      (jump M (.simulate (some M.base.main))))
  | .simulate l => pop M .input (.branch (fun r => r.2.isSome)
      (.branch (bit M) (resume M l true) (resume M l false)) (finish M decision))
  | .dump => .pop (.inl M.queryStack) (fun r b => (r.1,b.map M.queryAlphabet))
      (.branch (fun r => r.2.isSome) (.push (.inr .rev) (bit M) (jump M .dump)) (jump M .write))
  | .write => pop M .rev (.branch (fun r => r.2.isSome)
      (.push (.inr .output) (bit M) (jump M .write)) (clean M .halt))

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin in
def machine (decision : Bool) : FinTM2 where
  K := Stack M
  Γ := Alphabet M
  Λ := Label M.base.Λ
  σ := Register M
  k₀ := .inr .input
  k₁ := .inr .output
  main := .header
  initialState := (M.base.initialState,none)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := instructions M decision

def bank (w : Work M) (input count rev output : List Bool) : Tapes M
  | .inl k => w k
  | .inr .input => input
  | .inr .count => count
  | .inr .rev => rev
  | .inr .output => output

def config (l : Option (Label M.base.Λ)) (r : M.base.σ) (w : Work M) (input count rev output : List Bool) : Cfg M :=
  ⟨l,(r,none),bank M w input count rev output⟩

def ready (l : Label M.base.Λ) (input : List Bool) (count : Nat) (rev : List Bool) : Cfg M :=
  config M (some l) M.base.initialState (fun _ => []) input (List.replicate count true) rev []

def playing (c : M.base.Cfg) (rest : List Bool) : Cfg M :=
  config M (some (.simulate c.l)) c.var c.stk rest [] [] []

def result (decision : Bool) (c : M.base.Cfg) := if decision then [report M c] else query M c

def value (decision : Bool) (bits : List Bool) : List Bool :=
  match ThresholdEncoding.readUnary bits with
  | none => []
  | some (n,raw) =>
    if n ≤ raw.length then result M decision (replay M (raw.take n) (raw.drop n)) else []

def lead (length : Nat) := 2 * length + 3

open Polynomial in
noncomputable def clock (decision : Bool) : Polynomial Nat :=
  let pre := C 2 * X + C 3
  pre + C 1 + C 2 * (X + pre * C (StackRunSize.machineBound (machine M decision)) + C 1)

end NPOracle.BitOracleReplayTM
