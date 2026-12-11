import Theoretical.Machines.BitOracle.BitOracleTimeModel

namespace NPOracle.BitOracleTime

open Turing

/-- The query is observed directly at a call instruction, before the
oracle tape is read and the reply instruction is selected. -/
def Machine.queryAt (M : Machine) (c : M.base.Cfg) : Option (List Bool) :=
  c.l.bind fun l =>
    if M.calls l then some ((c.stk M.queryStack).map M.queryAlphabet) else none

/-- Trace of the actual machine steps, with one list entry per issued
oracle query and no entry for ordinary steps. -/
inductive Trace {α : Type} (step : α → Option α) (queryAt : α → Option (List Bool)) :
    α → α → Nat → List (List Bool) → Prop
  | refl (a : α) : Trace step queryAt a a 0 []
  | next {a b c : α} {n : Nat} {queries : List (List Bool)}
      (h : step a = some b) (rest : Trace step queryAt b c n queries) :
      Trace step queryAt a c (n + 1) ((queryAt a).toList ++ queries)

def TraceWithin {α : Type} (step : α → Option α) (queryAt : α → Option (List Bool))
    (a b : α) (time : Nat) (queries : List (List Bool)) : Prop :=
  ∃ n ≤ time, Trace step queryAt a b n queries

def TracedComputesIn (M : Machine) (oracle : List Bool → Bool) (time : Polynomial Nat)
    (f : List Bool → List Bool) (batch : List Bool → List (List Bool)) : Prop :=
  ∀ input, ∃ c, TraceWithin (M.step oracle) M.queryAt (initList M.base (input.map M.inputAlphabet.symm))
    c (time.eval input.length) (batch input) ∧ c.l = none ∧ (c.stk M.base.k₁).map M.outputAlphabet = f input

end NPOracle.BitOracleTime
