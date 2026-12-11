import Theoretical.Machines.BitOracle.BitOracleTraceModel
import Theoretical.Machines.SAT.RawSATBatchModel
import Theoretical.Witness.ProbabilityModel

namespace NPOracle.BitOracleReplay

open Turing StateTransition BitOracleTime

/-- A bounded-error finite oracle machine. The time bound applies to each
coin string under the actual SAT oracle. Neither the number nor the order
of its queries is required to be independent of the replies. -/
def BPPWithSAT (language : List Bool → Prop) : Prop :=
  ∃ (M : Machine) (coins time : Polynomial Nat), ∀ word : List Bool,
    ∃ output : (Fin (coins.eval word.length) → Bool) → Bool,
      (∀ tape, ∃ c : M.base.Cfg, Nonempty (EvalsToInTime (M.step RawSATBatch.answerBit)
        (initList M.base ((RawSATBatch.beforeInput word tape).map M.inputAlphabet.symm)) (some c)
        (time.eval word.length)) ∧ c.l = none ∧ (c.stk M.base.k₁).map M.outputAlphabet = [output tape]) ∧
      3 * eventCount (Fin (coins.eval word.length) → Bool)
        (fun tape => output tape ≠ characteristic language word) ≤ Fintype.card (Fin (coins.eval word.length) → Bool)

variable (M : Machine)

def initial (input : List Bool) := initList M.base (input.map M.inputAlphabet.symm)
def query (c : M.base.Cfg) : List Bool := (c.stk M.queryStack).map M.queryAlphabet
def report (c : M.base.Cfg) : Bool := ((c.stk M.base.k₁).map M.outputAlphabet).head?.getD false

def instruction (l : M.base.Λ) (b : Bool) :=
  if M.calls l then M.resume l b else M.base.m l

/-- Each clock tick has one reply position. Ordinary instructions ignore
the reply. After a halt the remaining ticks preserve the entire state. -/
def advance (c : M.base.Cfg) (b : Bool) : M.base.Cfg :=
  match c.l with
  | none => c
  | some l => TM2.stepAux (instruction M l b) c.var c.stk

def replay (input replies : List Bool) : M.base.Cfg :=
  replies.foldl (advance M) (initial M input)

def system (language : List Bool → Prop) (input : List Bool) (n : Nat) : System n :=
  fun _ past => language (query M (replay M input (List.ofFn past)))

end NPOracle.BitOracleReplay
