import Theoretical.Hierarchy.Advice.PrefixSearchModel
import Theoretical.Hierarchy.Toda.TodaBatchModel

namespace NPOracle.PrefixSearch

open BitOracleTime BitOracleRepeat RawSATBatch Polynomial

/-- The prefix tester is a single SAT machine on framed words and tapes.
The output function is constrained on every input and every tape. -/
structure Tester where
  machine : Machine
  coins : Polynomial Nat
  time : Polynomial Nat
  out : ∀ q : List Bool, Transcript (coins.eval q.length) → Bool

namespace Tester

variable (P : Tester)

def Runs : Prop :=
  ∀ q t, DecidesOn P.machine answerBit (beforeInput q t) (P.time.eval q.length) (P.out q t)

def Accurate (R : Task) : Prop :=
  ∀ q : List Bool, 3 * (q.length + 1) * eventCount (Transcript (P.coins.eval q.length))
    (fun t => P.out q t ≠ characteristic R.extendible q) ≤ Fintype.card (Transcript (P.coins.eval q.length))

def oracle {n : Nat} (t : Transcript (P.coins.eval n)) (q : List Bool) : Bool :=
  if h : q.length = n then P.out q (fun i => t (Fin.cast (congrArg P.coins.eval h) i)) else false

variable (R : Task)

def attempt (w : List Bool) (t : Transcript (P.coins.eval (R.size w))) :=
  R.trial w (P.oracle (n := R.size w) t)

/-- A bound on the sum of the subroutine clocks along any trajectory.
The controller and final verification are accounted for separately. -/
noncomputable def subroutineTime :=
  (R.witness + 1) * P.time.comp (X + 1 + X + (R.witness + 1))

noncomputable def randomBits := P.coins.comp (X + 1 + X + (R.witness + 1))

def Reliable (L : List Bool → Prop) : Prop :=
  ∀ w : List Bool,
    (∀ t, P.attempt R w t = none ∨ P.attempt R w t = some (characteristic L w)) ∧
    3 * eventCount (Transcript (P.coins.eval (R.size w))) (fun t => P.attempt R w t = none) ≤
      Fintype.card (Transcript (P.coins.eval (R.size w)))

end Tester

end NPOracle.PrefixSearch
