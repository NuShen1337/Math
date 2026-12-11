import Theoretical.Witness.ProbabilityModel

open scoped BigOperators

namespace NPOracle

namespace Occupancy

variable {Ω Q : Type} [Fintype Ω]

def mean (prior f : Ω → ℝ) : ℝ := ∑ x, prior x * f x

noncomputable def indicator (event : Ω → Prop) (x : Ω) : ℝ :=
  @ite ℝ (event x) (Classical.propDecidable _) 1 0

noncomputable def hitCount {q : Nat} (trace : Ω → Fin q → Option Q) (bad : Q → Prop) (x : Ω) : ℝ :=
  ∑ i, indicator (fun x => ∃ z, trace x i = some z ∧ bad z) x

def secondMoment (prior density : Ω → ℝ) : ℝ := mean prior fun x => density x ^ 2

def variance (prior f : Ω → ℝ) : ℝ := mean prior fun x => (f x - mean prior f) ^ 2

end Occupancy

end NPOracle
