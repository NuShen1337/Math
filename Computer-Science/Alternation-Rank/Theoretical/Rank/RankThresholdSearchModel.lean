import Theoretical.Rank.GlobalRankEncodingModel
import Theoretical.Witness.OrderedLayerModel

namespace NPOracle

namespace OracleDecision

/-- Relabel each oracle address without changing the response tree. -/
def mapAddress {A B X : Type} (encode : A → B) : OracleDecision A X → OracleDecision B X
  | .result value => .result value
  | .ask address next => .ask (encode address) (fun answer => mapAddress encode (next answer))

end OracleDecision

namespace GlobalRankEncoding

def thresholdWord (I : Instance) (cut : Nat) : List Bool :=
  encodeInstance { I with threshold := cut }

/-- Parse the supplied instance, ignore its old threshold, and search its entire rank range. -/
def exactValueProgram (input : List Bool) : OracleDecision (List Bool) Nat :=
  match readInstance input with
  | none => .result 0
  | some I => (OracleDiagonal.rankSearch 0 I.queries).mapAddress (thresholdWord I)

end GlobalRankEncoding

namespace ActualRankEncoding

def thresholdWord (I : Instance) (cut : Nat) : List Bool :=
  encodeInstance { I with threshold := cut }

/-- Exact rank on valid encodings, with value zero on inputs rejected by the sign check. -/
def exactValueProgram (input : List Bool) : OracleDecision (List Bool) Nat :=
  match readInstance input with
  | none => .result 0
  | some I => (OracleDiagonal.rankSearch 0 I.queries).mapAddress (thresholdWord I)

end ActualRankEncoding

end NPOracle
