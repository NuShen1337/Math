import Theoretical.Quantum.HalfFrequencyEffectModel
import Theoretical.Quantum.OrderedGramSDPModel

open scoped BigOperators

namespace NPOracle.PhaseGram

/-- The spectrum induced by a probability distribution on legal one-batch phase words. -/
noncomputable def mixedSpectrum {a m : Nat} (weight : LegalWord a m → ℝ) (j : Fin (a + 1)) : ℝ :=
  ∑ w, weight w * wordSpectrum m w.val j

/-- The attainable parity score of a symmetric Gram with the given spectrum on an even cycle. -/
noncomputable def spectrumParityScore {a : Nat} (spectrum : Fin (a + 1) → ℝ) : ℝ :=
  1 / 2 + (∑ j, Real.sqrt (spectrum j * spectrum (oppositeFrequency j))) / (2 * (a + 1 : ℝ))

/-- The largest rank in the retained even cycle. Its number of ranks is
`2 * ((a + 1) / 2)` when `a > 0`. -/
def retainedRank (a : Nat) : Nat := if a % 2 = 0 then a - 1 else a

/-- The optimal one-query score on a retained even cycle of length `a + 1`. -/
noncomputable def oneQueryCosecantScore (a : Nat) : ℝ :=
  1 / 2 + (1 / (a + 1 : ℝ) ^ 2) *
    ∑ j : Fin (a + 1), |Real.sin ((2 * j.val + 1 : ℝ) * Real.pi / (a + 1))|⁻¹

end NPOracle.PhaseGram
