import Theoretical.Machines.Circuits.CircuitSATRankModel
import Theoretical.Machines.Circuits.CircuitSATGeneratorTM
import Theoretical.Rank.RankNondeterministicTime
import Theoretical.Tiling.TilingActualCompilerCleanTM

namespace NPOracle.CircuitSATGeneratorTM

open NondeterministicTime

/-- The circuit-based SAT generators preserve the accepted wire language
on arbitrary bit strings, including malformed instances. -/
theorem rank_language_eq : RankLanguage = ActualRankEncoding.Language := by
  funext word
  apply propext
  exact exists_congr (fun I => and_congr_right' (generated_accepts I))

theorem rank_exponential_time :
    NTIME₂ (fun length => 2 ^ (10 * length + 30)) RankLanguage := by
  rw [rank_language_eq]
  exact RankNondeterministic.actual_exponential_time

theorem rank_in_nexp : NEXP₂ RankLanguage := by
  rw [rank_language_eq]
  exact RankNondeterministic.actual_in_nexp

/-- The original fixed-last-bit output is a polynomial-time reduction
from raw tiling instances to the circuit-based SAT-generator rank language. -/
theorem tiling_reduction :
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) id GridTiling.reduceTilingActual) ∧
      ∀ raw, RankLanguage (GridTiling.reduceTilingActual raw) ↔ GridTiling.TilingLanguage raw :=
  GridTiling.TilingActualCompilerCleanTM.polynomial_sat_reduction

end NPOracle.CircuitSATGeneratorTM
