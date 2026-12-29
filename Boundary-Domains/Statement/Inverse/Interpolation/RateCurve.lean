import Statement.Inverse.Advance.AdvanceData

/-! # The intrinsic scale of the clock at one order -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

def amplitude (j : ℕ) := (L.orderAt j)^(L.δ-1)

def pace := (1-L.δ)*((7/8:ℝ)*L.c*L.γ)
def speedLimit := 4*(1-L.δ)*L.γ*L.c/L.a

def heightCost (d : ℕ) := (1+log d)^(-L.m)

def depthCost (k : ℕ) := (1+(k:ℝ))^(-(L.m+1))

def window (d : ℕ) := max (L.heightCost d) (L.depthCost (d.factorization 2))

def profile (D : ℕ) := if 11 ∣ D then L.window (D/11) else 1

def costScale (j : ℕ) := (1+(j:ℝ))^(-L.m)

def ampFloor := min 1 L.pace
def ampRoof := max 1 L.speedLimit
def ceiling := (L.ampFloor)^(-L.m)
def floorCoeff := (L.ampRoof)^(-L.m)

end BoundaryDomains.Clock.Curve
