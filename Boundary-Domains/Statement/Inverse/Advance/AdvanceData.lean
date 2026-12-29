import Statement.Inverse.Profiles.CurveData

/-! # A finite telescoping potential for the cumulative lead -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

def gapFactor (s : ℝ) := s^(2-L.δ)

def advance (s : ℝ) :=
  (11/10:ℝ)*L.b*L.γ*L.gapFactor s + (17/10:ℝ)*L.b^2 * (s * L.ratio s ^ 2)

def potential (x : ℝ) :=
  if x ≤ 1-L.δ then 1/(1-x) else L.γ + L.γ^2*(x-(1-L.δ))

def charge (j : ℕ) := (100/93:ℝ)*L.advance (L.orderAt j)

def lead (j : ℕ) := ∑ i ∈ Finset.range j, L.charge i

end BoundaryDomains.Clock.Curve
