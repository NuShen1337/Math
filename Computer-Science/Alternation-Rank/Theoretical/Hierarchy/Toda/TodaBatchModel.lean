import Theoretical.Machines.BitOracle.BitBatchSubstitutionModel
import Theoretical.Hierarchy.Toda.TodaH1Model

namespace NPOracle.TodaExistential.Timed

open RawSATBatch BitOracleTime

/-- The generator and its batch must work for every possible oracle,
including off the actual run. Only the error test uses the chosen NP language. -/
def InBPPNPBatch (L : List Bool → Prop) :=
  ∃ O, InNP O ∧ ∃ A : PolynomialSATBatchDecision, ∀ w,
    3 * eventCount (Transcript (A.coins.eval w.length)) (fun t =>
      A.output (characteristic O) w t ≠ characteristic L w) ≤
        Fintype.card (Transcript (A.coins.eval w.length))

end NPOracle.TodaExistential.Timed
