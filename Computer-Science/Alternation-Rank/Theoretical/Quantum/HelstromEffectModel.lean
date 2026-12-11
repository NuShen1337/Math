import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Trace

open scoped ComplexOrder

namespace NPOracle

variable {I : Type} [DecidableEq I]

/-- A binary measurement effect. Its complementary outcome uses `1 - E`. -/
def IsBinaryEffect (E : Matrix I I ℂ) : Prop :=
  E.PosSemidef ∧ (1 - E).PosSemidef

/-- The probability of a correct outcome with equal prior probabilities. -/
noncomputable def binaryDensitySuccess [Fintype I] (ρ₀ ρ₁ E : Matrix I I ℂ) : ℝ :=
  ((Matrix.trace (E * ρ₀)).re + (Matrix.trace ((1 - E) * ρ₁)).re) / 2

end NPOracle
