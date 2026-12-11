import Paper.EmptyIndependentModel
import Theoretical.Witness.OrderedLayerModel

namespace NPOracle.EmptySearch

variable {n : Nat}

/-- Alternating chains in the Boolean interval from zero to ceiling. -/
def cube (g : Transcript n → Bool) (ceiling : Transcript n) (k : Nat) : Prop :=
  ∃ v : Fin (k+1) → Transcript n, v 0 = zeroTranscript n ∧ Alternates g v ∧
    (∀ a b, a < b → ∀ i, v a i = true → v b i = true) ∧
    ∀ a i, v a i = true → ceiling i = true

noncomputable def threshold (g : Transcript n → Bool) (F : System n) (k : Nat) : Bool :=
  @decide (RankAtLeast (EmptyIndependent.empty n) g F k) (Classical.propDecidable _)

def search (n : Nat) := OracleDiagonal.rankSearch 0 (n.log2 + 1)

end NPOracle.EmptySearch
