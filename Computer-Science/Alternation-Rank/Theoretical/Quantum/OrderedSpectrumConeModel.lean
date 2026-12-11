import Theoretical.Quantum.OrderedSpectrumOptimumModel

open scoped BigOperators

namespace NPOracle.PhaseGram

/-- The legal phase words with positive first sign, represented by the bit false at rank zero. -/
def NormalizedWord (a m : Nat) :=
  {w : LegalWord a m // w.val 0 = false}

noncomputable instance (a m : Nat) : Fintype (NormalizedWord a m) := by
  unfold NormalizedWord
  exact Fintype.ofFinite _

/-- The spectrum induced by weights on the normalized representatives. -/
noncomputable def normalizedMixedSpectrum {a m : Nat}
    (weight : NormalizedWord a m → ℝ) (j : Fin (a + 1)) : ℝ :=
  ∑ w, weight w * wordSpectrum m w.val.val j

/-- A score threshold encoded by a nonnegative cone variable for each pair of frequencies. -/
def SpectrumConeFeasible {a m : Nat} (p : ℝ) : Prop :=
  ∃ w : NormalizedWord a m → ℝ, (∀ v, 0 ≤ w v) ∧ (∑ v, w v) = 1 ∧
  ∃ t : Fin (a + 1) → ℝ, (∀ j, 0 ≤ t j) ∧
    (∀ j, (t j) ^ 2 ≤ normalizedMixedSpectrum w j * normalizedMixedSpectrum w (oppositeFrequency j)) ∧
    p ≤ 1 / 2 + (∑ j, t j) / (2 * (a + 1 : ℝ))

end NPOracle.PhaseGram
