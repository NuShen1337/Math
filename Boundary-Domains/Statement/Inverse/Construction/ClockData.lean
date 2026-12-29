import Statement.Inverse.Construction.OrderedData
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The two matrices in the neutral clock -/

noncomputable section
namespace BoundaryDomains.Clock

open Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {d : ℕ}

def stepSize (p : ℕ) : ℝ := 1/(32*p)

def scale (p q : ℕ) : ℝ :=
  3 * stepSize p * (1-stepSize p) ^ (-((p:ℝ)/q))

def reading (p q : ℕ) (R H : Square d) : Square d :=
  (1-stepSize p) • (R^q) + stepSize p • (R^p * H * R^p)

def nextReading (p q : ℕ) (R H : Square d) : Square d :=
  reading p q R H - (2*stepSize p) • (R^p)

end BoundaryDomains.Clock
