import Statement.Inverse.Estimates.LocalData

/-! # The cost of a specified set of missing columns -/

noncomputable section
namespace BoundaryDomains.Gauge

open Matrix Bounds
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n p q l k r : ℕ} {z : ℝ} {a : Allowance}
    {X Y Z : Block ℂ m n} {U V : Block ℂ n p}

def Covers (a : Allowance) (d : ℕ) (z : ℝ) (lost : ℕ) : Prop :=
  z ≤ a.z ∧ (match a.method with
    | .split => (lost : ℝ)
    | .meanSquare => (d:ℝ)*z^2 + lost) ≤ a.loss

def Permits (a : Allowance) (k : ℕ) : Prop :=
  a.method = .split → k*a.z < 1

end BoundaryDomains.Gauge
