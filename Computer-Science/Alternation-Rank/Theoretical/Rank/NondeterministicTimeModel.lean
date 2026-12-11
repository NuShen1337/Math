import Mathlib.Computability.TuringMachine.Computable

namespace NPOracle.NondeterministicTime

open Turing

/-- A finite multitape stack machine with a finite choice at each step.
Every stack alphabet is finite, including the work alphabets. -/
structure Machine where
  base : FinTM2
  workAlphabets : ∀ k : base.K, Fintype (base.Γ k)
  inputAlphabet : base.Γ base.k₀ ≃ Bool
  Choice : Type
  choiceFinite : Fintype Choice
  instructions : Choice → base.Λ → TM2.Stmt base.Γ base.Λ base.σ
  accept : base.σ → Bool

abbrev Machine.Config (M : Machine) := TM2.Cfg M.base.Γ M.base.Λ M.base.σ

def Machine.start (M : Machine) (input : List Bool) : M.Config :=
  initList M.base (input.map M.inputAlphabet.symm)

def Machine.step (M : Machine) (choice : M.Choice) (c : M.Config) : Option M.Config :=
  TM2.step (M.instructions choice) c

inductive Run {State Choice : Type} (transition : Choice → State → Option State) : State → Nat → State → Prop where
  | refl (c : State) : Run transition c 0 c
  | step {a b c : State} {time : Nat} (choice : Choice)
      (move : transition choice a = some b) (tail : Run transition b time c) : Run transition a (time + 1) c

/-- Bounded nondeterministic acceptance. A path that has not accepted at
the supplied time bound does not contribute to acceptance. -/
def Machine.acceptsWithin (M : Machine) (input : List Bool) (clock : Nat) : Prop :=
  ∃ c time, Run M.step (M.start input) time c ∧ time ≤ clock ∧ c.l = none ∧ M.accept c.var = true

def NTIME₂ (clock : Nat → Nat) (language : List Bool → Prop) : Prop :=
  ∃ M : Machine, ∀ input, language input ↔ M.acceptsWithin input (clock input.length)

def NEXP₂ (language : List Bool → Prop) : Prop :=
  ∃ p : Polynomial Nat, NTIME₂ (fun length => 2 ^ p.eval length) language

end NPOracle.NondeterministicTime
