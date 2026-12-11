import Paper.ActivationModel
import Paper.TreeModel
import Paper.Score

namespace NPOracle.LinearSeparation

/-- L pairs followed by a positive sink. -/
def graph (L : Nat) : SignedDAG (2*L+1) where
  pos i _ := i.val = 2*L
  neg i j := i.val < 2*L ∧ j.val / 2 + 1 = i.val / 2

end NPOracle.LinearSeparation
