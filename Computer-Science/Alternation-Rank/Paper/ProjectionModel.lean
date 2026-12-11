import Theoretical.Witness.ProbabilityModel

open scoped BigOperators

namespace NPOracle

noncomputable def nonemptyBucketMass {Ω : Type} [Fintype Ω]
    (prior : Ω → ℝ) (load : Ω → Nat) : ℝ :=
  ∑ z, prior z * (if 0 < load z then 1 else 0)

end NPOracle
