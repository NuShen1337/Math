import Theoretical.Witness.ProbabilityModel

open scoped BigOperators

namespace NPOracle.FiniteConcentration

noncomputable def uniformMean {A : Type} [Fintype A] (f : A → ℝ) : ℝ :=
  ∑ a, uniformPrior A a * f a

end NPOracle.FiniteConcentration
