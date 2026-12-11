import Theoretical.Machines.SAT.RawSATBatchRepeatModel
import Theoretical.Hierarchy.Advice.AdaptiveSATBlocksModel

namespace NPOracle.RawSATBatch

open AdaptiveSATBlocks

def splitTapes {copies coins : Nat} : Transcript (copies * coins) ≃ (Fin copies → Transcript coins) where
  toFun := readTable
  invFun tapes slot := tapes (finProdFinEquiv.symm slot).1 (finProdFinEquiv.symm slot).2
  left_inv t := by
    funext i
    change t (finProdFinEquiv (finProdFinEquiv.symm i)) = t i
    rw [Equiv.apply_symm_apply]
  right_inv t := by
    funext i j
    exact congrArg (fun pos : Fin copies × Fin coins => t pos.1 pos.2) (finProdFinEquiv.symm_apply_apply (i, j))

def amplifiedRaw {coins slots : Nat} (sim : TimedSimulator coins slots) (k : Nat) :
    RawSimulator (Transcript ((2 * k) * coins)) ((2 * k) * slots) where
  query word tape := (sim.simulator.repeat k).query word (splitTapes tape)
  output word tape := (sim.simulator.repeat k).output word (splitTapes tape)

end NPOracle.RawSATBatch
