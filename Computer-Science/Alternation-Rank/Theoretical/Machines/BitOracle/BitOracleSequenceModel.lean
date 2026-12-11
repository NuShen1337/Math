import Theoretical.Machines.BitOracle.BitOraclePrecomposeModel
import Theoretical.Machines.BitOracle.BitQuerySubstitutionModel

namespace NPOracle.BitOracleSequence

open Turing StateTransition BitOracleTime BitMachineCompose

section Recode

variable {K Λ σ : Type} {Γ Δ : K → Type} (e : ∀ k, Γ k ≃ Δ k)

/-- Change the symbols on each stack without changing the program's
register, labels, or running time. -/
def recode : TM2.Stmt Γ Λ σ → TM2.Stmt Δ Λ σ
  | .push k f q => .push k (fun r => e k (f r)) (recode q)
  | .peek k f q => .peek k (fun r x => f r (x.map (e k).symm)) (recode q)
  | .pop k f q => .pop k (fun r x => f r (x.map (e k).symm)) (recode q)
  | .load f q => .load f (recode q)
  | .branch f q r => .branch f (recode q) (recode r)
  | .goto f => .goto f
  | .halt => .halt

def recorded (c : TM2.Cfg Γ Λ σ) : TM2.Cfg Δ Λ σ :=
  ⟨c.l,c.var,fun k => (c.stk k).map (e k)⟩

end Recode

variable (A B : Machine)

/-- The first stage restores every stack other than its output. Its
query stack is distinct from the two data ports. -/
def Separate : Prop := A.base.k₀ ≠ A.queryStack ∧ A.base.k₁ ≠ A.queryStack

def Clean (O : List Bool → Bool) (data out : List Bool) (time : Nat) : Prop :=
  Nonempty (EvalsToInTime (A.step O) (BitOracleReplay.initial A data)
    (some (haltList A.base (out.map A.outputAlphabet.symm))) time)

/-- Both stages use the same physical oracle port. At the handoff the
first stage has restored that port, even if the second stage uses it
as an input or output tape. -/
def port (k : A.base.K) : Σ j : Slot A.base B.base, A.base.Γ k ≃ Alphabet A.base B.base j :=
  if h : k = A.queryStack then
    ⟨.inr (some B.queryStack), (Equiv.cast (congrArg A.base.Γ h)).trans
      (A.queryAlphabet.trans B.queryAlphabet.symm)⟩
  else ⟨.inl k,Equiv.refl _⟩

def slot (k : A.base.K) := (port A B k).1

abbrev Symbols (k : A.base.K) := Alphabet A.base B.base (slot A B k)

def encode (k : A.base.K) : A.base.Γ k ≃ Symbols A B k := (port A B k).2

def phase : StackPhaseLink.Phase (Symbols A B) A.base.Λ A.base.σ
    (Alphabet A.base B.base) (Label A.base.Λ B.base.Λ) (Register A.base B.base) where
  slot := slot A B
  alphabet _ := rfl
  load := Sum.elim id (fun _ => A.base.initialState)
  save := .inl
  label := .first
  stop := .begin

def program : Label A.base.Λ B.base.Λ → Code A.base B.base
  | .first l => StackPhaseLink.code (phase A B) (recode (encode A B) (A.base.m l))
  | l => instructions A.base B.base A.outputAlphabet B.inputAlphabet l

def asks : Label A.base.Λ B.base.Λ → Bool
  | .first l => A.calls l
  | .second l => B.calls l
  | _ => false

def branchCode : Label A.base.Λ B.base.Λ → Bool → Code A.base B.base
  | .first l, b => StackPhaseLink.code (phase A B) (recode (encode A B) (A.resume l b))
  | .second l, b => StackPhaseLink.code (secondPhase A.base B.base) (B.resume l b)
  | _, _ => .halt

def sequence : Machine where
  base := { BitMachineCompose.machine A.base B.base A.outputAlphabet B.inputAlphabet with
    m := program A B }
  inputAlphabet := A.inputAlphabet
  outputAlphabet := B.outputAlphabet
  queryStack := .inr (some B.queryStack)
  queryAlphabet := B.queryAlphabet
  calls := asks A B
  resume := branchCode A B

end NPOracle.BitOracleSequence
