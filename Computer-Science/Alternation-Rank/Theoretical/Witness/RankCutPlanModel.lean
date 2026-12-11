import Theoretical.Rank.RankProgramModel
import Theoretical.Hierarchy.Toda.TodaWitnessModel
import Theoretical.Machines.BitOracle.BitOracleTimeModel

namespace NPOracle.RankCutPlan

open RankTruncation

abbrev Test (a : Nat) := MonotoneTest (Fin (a+1)) (· ≤ ·)
abbrev Plan (a r m : Nat) := MonotoneBatchPlan (Fin (a+1)) (· ≤ ·) r m

/-- Replace every test in a batch by a threshold query, then branch on
the entire answer list. The original plan fixes both resource budgets. -/
def eval {a : Nat} (cut : Test a → Nat) (reply : Nat → Bool) :
    {r m : Nat} → Plan a r m → Bool
  | _,_,.stop b => b
  | _,_,.batch qs next => eval cut reply (next (qs.map fun q => reply (cut q)))

def realizes {a : Nat} (cut : Test a → Nat) : Prop :=
  ∀ q, cut q ≤ a+1 ∧ ∀ i, q.answer i = decide (cut q ≤ i.val)

noncomputable def reply (O : List Bool → Prop) (word : List Bool) (k : Nat) : Bool :=
  BitOracleTime.characteristic O (ThresholdEncoding.unary k ++ word)

end NPOracle.RankCutPlan
