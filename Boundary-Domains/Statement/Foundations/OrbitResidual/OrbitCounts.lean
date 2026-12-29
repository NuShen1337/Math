import Statement.Foundations.Experiments.ResidualData
import Statement.Foundations.Correction.CoordinateLines

/-! # A cyclic covering test on two unitary matrices -/

noncomputable section
namespace BoundaryDomains.CyclicCost

open Matrix Finset Residual Correction
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {s d : ℕ} {z : ℝ}

def residual (s : ℕ) (U V : Square d) : Square d :=
  (∑ i : Fin s, U^i.val * half V * (U^i.val)ᴴ) - 1

def step (s : ℕ) [NeZero s] : Square s :=
  Matrix.of fun i j => if i = j+1 then 1 else 0

def readings (s : ℕ) (z : ℝ) : Set ℝ :=
  {r | ∃ d : ℕ, 0 < d ∧ ∃ U V : Square d,
    U ∈ unitary (Square d) ∧ V ∈ unitary (Square d) ∧
    (↑(badCount (half V) z + badCount (residual s U V) z) : ℝ) / d = r}

end BoundaryDomains.CyclicCost
