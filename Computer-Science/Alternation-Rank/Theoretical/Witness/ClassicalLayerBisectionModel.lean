import Theoretical.Machines.Core.ClockedLayerThresholdModel
import Theoretical.Rank.RankBisectionTMModel

namespace NPOracle.OracleDiagonal.ClassicalLayerBisection

noncomputable def answer (q : Nat) (O : Oracle) (bits : Word) : Bool :=
  (ClockedLayerThreshold.query q (ThresholdEncoding.readNat bits)).answer O

def clock (q : Nat) : Nat := RankBisectionTM.timeBound [] [] q

end NPOracle.OracleDiagonal.ClassicalLayerBisection
