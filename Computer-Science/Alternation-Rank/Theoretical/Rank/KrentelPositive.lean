import Theoretical.Rank.KrentelClass
import Paper.EmptySearch

namespace NPOracle.Krentel

open NegativeRaw EmptyRaw ThresholdEncoding

/-- No information about the positive edges is needed by the exact
value machine. Only the circuit word determines the result. -/
theorem positive_value (w out : List Bool) (G : SignedDAG (D0.width w))
    (signs : ∀ i j, ¬G.neg i j) :
    out = exactBits w ↔ out.length = rounds w ∧
      IsRank G (D0.eval w) (topSystem _) (readNat out) := by
  rw [exactBits_iff]
  simp only [IsRank,EmptySearch.positive_global signs]

end NPOracle.Krentel
