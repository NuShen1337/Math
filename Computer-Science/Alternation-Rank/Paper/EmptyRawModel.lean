import Paper.NegativeRawDirectModel
import Paper.EmptyIndependentModel
import Paper.NegativePPModel

namespace NPOracle.EmptyRaw

open NegativeSharp

def language (u : List Bool) : Prop :=
  ∃ w k, u = SATQueryCertificate.frame w (ThresholdEncoding.unary k) ∧
    RankAtLeast (EmptyIndependent.empty (NegativeRaw.D0.width w)) (NegativeRaw.D0.eval w)
      (topSystem _) k

def level (u : List Bool) := (cutWord u).length - 1

end NPOracle.EmptyRaw
