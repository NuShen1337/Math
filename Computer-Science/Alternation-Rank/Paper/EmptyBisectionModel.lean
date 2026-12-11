import Paper.EmptyRawModel
import Paper.EmptySearchModel
import Theoretical.Rank.RankBisectionTMModel

namespace NPOracle.EmptyRaw

open NegativeSharp NegativeRaw ThresholdEncoding SATQueryCertificate

def rounds (w : List Bool) := (D0.width w).log2 + 1
def header (w : List Bool) := frame w []

/-- Cap every query at the first impossible rank, including malformed inputs. -/
def translate (u : List Bool) :=
  frame (instanceWord u) (unary (min (D0.width (instanceWord u) + 1) (readNat (cutWord u))))

noncomputable def answer (u : List Bool) : Bool :=
  @decide (language (translate u)) (Classical.propDecidable _)

end NPOracle.EmptyRaw
