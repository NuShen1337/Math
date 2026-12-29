import Statement.Inverse.Interpolation.RateCurve

/-! # Interpolation on the dyadic intervals of an arbitrary integer order -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

def ramp (k j : ℕ) : ℝ := min 1 (max 0 (2*(j:ℝ)/k-1))

def height (d i : ℕ) := Nat.log 2 (d/i)

def fraction (d i j : ℕ) : ℝ := 2-2*(2:ℝ)^j*i/d

def position (d i : ℕ) :=
  ramp (d.factorization 2) (height d i) * fraction d i (height d i)

def interpolate (j : ℕ) (u : ℝ) := L.levelAt j - u*L.stepAt j

def point (d i : ℕ) := L.interpolate (height d i) (position d i)

def inputValues (d : ℕ) (i : Fin d) := L.point d (i.val+1)

def changeBound := L.c*L.γ*L.c/L.a * L.ceiling^(2-L.δ)

def shiftBound := (4*L.c*L.ceiling + L.changeBound)*4^(L.m+1)

def roundBound := 4*L.c*L.ceiling*(1+L.m)^L.m

def allowance := L.shiftBound + L.roundBound + 1

end BoundaryDomains.Clock.Curve
