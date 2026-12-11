import Theoretical.LocalCert.OccupancyModel
import Mathlib.Analysis.MeanInequalitiesPow

open scoped BigOperators

namespace NPOracle.Occupancy

variable {Ω : Type} [Fintype Ω]

def eventMean (s : Finset Ω) (prior density : Ω → ℝ) : ℝ :=
  ∑ x ∈ s, prior x * density x

def eventPrior (s : Finset Ω) (prior : Ω → ℝ) : ℝ := ∑ x ∈ s, prior x

noncomputable def renyiMoment (α : ℝ) (prior density : Ω → ℝ) : ℝ :=
  mean prior (fun x => density x ^ α)

noncomputable def bernoulliMoment (α β v : ℝ) : ℝ :=
  v ^ α * β ^ (1 - α) + (1 - v) ^ α * (1 - β) ^ (1 - α)

noncomputable def renyiDivergence (α : ℝ) (prior density : Ω → ℝ) : ℝ :=
  Real.log (renyiMoment α prior density) / (α - 1)

end NPOracle.Occupancy
