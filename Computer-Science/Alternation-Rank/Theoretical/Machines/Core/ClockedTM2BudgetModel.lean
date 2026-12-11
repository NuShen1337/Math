import Theoretical.Rank.NondeterministicTimeModel
import Theoretical.Machines.Core.BinaryWordModel

namespace NPOracle.ClockedTM2Budget

variable {S Choice : Type}

structure Configuration (State : Type) where
  state : State
  fuel : List Bool

/-- Spend one little-endian unit of fuel before every original
transition. Exhaustion admits no further transitions. -/
def transition (step : Choice → S → Option S) (choice : Choice)
    (current : Configuration S) : Option (Configuration S) := do
  let remainder ← BinaryWord.decrement current.fuel
  let ready ← step choice current.state
  pure ⟨ready, remainder⟩

end NPOracle.ClockedTM2Budget
