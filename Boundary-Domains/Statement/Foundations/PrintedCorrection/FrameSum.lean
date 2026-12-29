import Statement.Foundations.PrintedCorrection.CorrectionWeights
import Statement.Foundations.Correction.CoordinateLines
import Statement.Inverse.Estimates.LocalData

/-! # The clique sum, the deficit and the split rank and norm allowance -/

noncomputable section
namespace BoundaryDomains.PrintedCorrection

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator

variable {k d n s : ℕ} {F : Coeff} {z : ℝ}

def panelRank (P : Table (Site k) d) (j : Arm k) (p : Prompt) :=
  totalRank (P ∘ row j p)

def frameRank (P : Table (Site k) d) := totalRank (P ∘ Sum.inl)

def total (P : Table (Site k) d) :=
  frameRank P + ∑ j, ∑ p : Extra, panelRank P j p.val

def loss (P : Table (Site k) d) :=
  (d - frameRank P) + ∑ j, ∑ p : Extra, (d - panelRank P j p.val)

def pick (j : Arm k) (i : Answer) := slot j (.inl i)

def put (Y : Arm k → Table Vertex (k+4)) : Table (Site k) (k+4)
  | .inl i => Correction.line i
  | .inr (j,p,i) => Y j (.inl (p,i))

def scale (k : ℕ) (hz : 0 ≤ z) (c : ℕ) : Gauge.Allowance where
  method := .split
  z := 2*((k:ℝ)+4)^2*z
  loss := (c:ℝ)/20
  nonnegative := by positivity
  valid := by positivity

end BoundaryDomains.PrintedCorrection
