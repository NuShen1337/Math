import Theoretical.Hierarchy.Toda.TodaTwoBlocksModel

namespace NPOracle.TodaExistential.Timed.PaddedBatch

open RawSATBatch BinaryResidue

/-- A single bound for all lengths, including length zero. -/
def Poly (f : Nat → Nat) : Prop := ∃ p : Polynomial Nat, ∀ n, f n ≤ p.eval n

noncomputable def fixedBits (A : PolynomialSATBatchDecision) (n : Nat) : Nat :=
  rounds A n * wordParityCoinCountBound n

end NPOracle.TodaExistential.Timed.PaddedBatch
