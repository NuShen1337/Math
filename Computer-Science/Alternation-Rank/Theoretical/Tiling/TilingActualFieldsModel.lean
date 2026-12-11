import Theoretical.Tiling.TilingFormulaEncodingModel

namespace NPOracle.GridTiling.TilingActualFields

open ThresholdEncoding

/-- Extend a square plane by writing one unused column and one last row.
Return the untouched suffix so both planes can be consumed in order. -/
def padRows (width : Nat) : Nat → List Bool → List Bool × List Bool
  | 0, word => (List.replicate width true ++ [false], word)
  | rows + 1, word =>
    let (padded, rest) := padRows width rows (word.drop width)
    (word.take width ++ [false] ++ padded, rest)

def signs (q : Nat) (word : List Bool) : List Bool :=
  let (positive, rest) := padRows q q word
  let (negative, _) := padRows q q rest
  positive ++ negative

def packed (q : Nat) (signWord formula threshold : List Bool) : List Bool :=
  unary (q + 1) ++ signs q signWord ++ GlobalRankEncoding.trueFields 0 q ++
    unary 1 ++ unary q ++ formula ++ unary 0 ++ unary q ++ threshold

end NPOracle.GridTiling.TilingActualFields
