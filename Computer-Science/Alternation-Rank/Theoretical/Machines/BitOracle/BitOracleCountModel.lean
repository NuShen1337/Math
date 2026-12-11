import Theoretical.Machines.BitOracle.BitOracleFiniteModel
import Theoretical.Hierarchy.Toda.TodaCountCircuitModel

namespace NPOracle.BitOracleCount

open Turing StateTransition Polynomial BitOracleTime BitOracleReplay BitOracleRepeat BitOracleFinite RawSATBatch

noncomputable section

variable (M : Machine)

def decode (xs : List Bool) := xs.foldl (fun a b => 2*a + b.toNat) 0

def parityLanguage (word : List Bool) := BinaryResidue.wordCircuitParity word = true

/-- A successful tape must return the entire count. Binary outputs are
most significant bit first, with leading zeroes allowed. -/
def EventuallyCount : Prop :=
  ∃ (cut : Nat) (A : Machine) (coins time : Polynomial Nat), ∀ word : List Bool, cut ≤ word.length →
    ∃ out : Transcript (coins.eval word.length) → List Bool,
      (∀ tape, ∃ c : A.base.Cfg, Nonempty (EvalsToInTime (A.step answerBit) (initial A (beforeInput word tape))
        (some c) (time.eval word.length)) ∧ c.l = none ∧ (c.stk A.base.k₁).map A.outputAlphabet = out tape) ∧
      3 * eventCount (Transcript (coins.eval word.length))
        (fun t => decode (out t) ≠ TodaCountLift.exactCount word) ≤ Fintype.card (Transcript (coins.eval word.length))

/-- The two scanning labels store the complement of the last bit seen.
The default word of length zero represents zero. -/
def program : BitOracleFinite.Label M → BitOracleFinite.Code M
  | .inr l => StackPhaseLink.code (BitOracleFinite.phase M) (M.base.m l)
  | .inl flag => .peek (some M.base.k₁) (fun r b => (r.1,b.isSome))
      (.branch Prod.snd
        (.pop (some M.base.k₁) (fun r b => (r.1,(b.map M.outputAlphabet).getD false))
          (.goto fun r => .inl (!r.2)))
        (.push none (fun _ => !flag) .halt))

def lowBit : Machine :=
  let A := BitOracleFinite.machine M (fun _ => False) 0
  { A with base := { A.base with main := .inr M.base.main, m := program M } }

def lowTime (coins time : Polynomial Nat) :=
  time + (C 2 * X + C 1 + coins + time * C (growth M) + C 1)

end

end NPOracle.BitOracleCount
