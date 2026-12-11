import Theoretical.Witness.MultiRoundSimModel
import Theoretical.Rank.RankProgramModel
import Theoretical.Witness.RankCutPlanModel
import Theoretical.Hierarchy.Toda.TodaWitnessModel

namespace NPOracle.Q2Simulator

open MultiRoundSim RankTruncation TodaExistential.Timed

/-- Effective change budget `K = min a (balancedCapacity r m - 1)`. -/
abbrev budgetK (a r m : Nat) : Nat := rotK a r m

/-- Fair-bit block width covering the cycle period of `budgetK a r m`. -/
abbrev blockBits (a r m : Nat) : Nat := rotBits a (budgetK a r m)

/-- Total number of fair coin bits consumed by `t` rejection-sampling blocks. -/
abbrev coinWidth (a r m t : Nat) : Nat := t * blockBits a r m

/-- Pair an instance with its fair coin tape for bounded rejection sampling. -/
abbrev Input {A : Type} (a r m t : A → Nat) : Type :=
  Σ x : A, Transcript (coinWidth (a x) (r x) (m x) (t x))

/-- Framed input word matching `RawSATBatch.beforeInput`. -/
def encodeInput {A : Type} (s : A → List Bool) {a r m t : A → Nat} (z : Input a r m t) :
    List Bool :=
  RawSATBatch.beforeInput (s z.1) z.2

/-- Rotation selected by bounded rejection sampling from `z.2`. -/
def rotation {A : Type} {a r m t : A → Nat} (z : Input a r m t) :
    WitnessBreakpoint.Rotation :=
  sampleRotation (a z.1) (budgetK (a z.1) (r z.1) (m z.1))
    (blockBits (a z.1) (r z.1) (m z.1)) (t z.1)
    (min_le_left _ _) (Nat.le_pow_clog (by decide) _) z.2

/-- The Q2 multi-round simulator, instantiated from the shared `breakpointProtocol`
using unary threshold queries matching `RankCutPlan.thresholds`. -/
def protocol {A : Type} (s : A → List Bool) (D : A → Program)
    (a r m t : A → Nat) : Protocol (Input a r m t) SearchState :=
  breakpointProtocol
    (fun z => r z.1)
    (fun z => m z.1)
    (fun z => rotation z)
    (fun z k => ThresholdEncoding.unary k ++ s z.1)
    (fun z => (D z.1).bottom)

end NPOracle.Q2Simulator
