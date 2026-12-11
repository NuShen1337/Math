import Theoretical.Tiling.TilingTileRowsTMModel

namespace NPOracle.GridTiling.TilingTileRowsTM

open ThresholdEncoding StateTransition

noncomputable section

def rowsClockCoefficient (tileCoefficient : Nat) : Nat := 10000 * (bankSlots.length+1) *
  (StackRunSize.machineBound TilingTilePayloadTM.machine+1) * (tileCoefficient+1)

end

end NPOracle.GridTiling.TilingTileRowsTM
