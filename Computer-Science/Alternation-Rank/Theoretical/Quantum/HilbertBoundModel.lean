import Mathlib.Analysis.Real.Sqrt

namespace NPOracle

namespace HilbertBound

noncomputable def entry (a b : Nat) : ℝ := 1 / ((a : ℝ) + b + 1)

noncomputable def weight (b : Nat) : ℝ := 1 / Real.sqrt ((b : ℝ) + 1)

end HilbertBound

end NPOracle
