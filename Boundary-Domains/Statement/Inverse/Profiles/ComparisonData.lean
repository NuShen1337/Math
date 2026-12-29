import Statement.Inverse.Profiles.CurveData

/-! # The pencil and the weights used for its spectral comparison -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

def speed (s : ℝ) := L.a * L.δ * s^(L.δ-1) + 2*L.b*s

def gap (t s : ℝ) := L.a * s^L.δ - t*L.c*s

def drift (t r : ℝ) := L.a*L.δ*r^(L.δ-1) - t*L.c

def steep (r : ℝ) := L.ratio r/(L.a-L.c*L.ratio r)

def quotient (t r w : ℝ) := (w-r)/(L.gap t w - L.gap t r)

def bend (t r w : ℝ) :=
  (w-r-(L.gap t w-L.gap t r)/L.drift t r) / (L.gap t w - L.gap t r)^2

def pencil (R H : Square d) (t : ℝ) :=
  reading L.p L.q R H - (t*L.c) • (R^L.p)

def line (A B : Square d) (t : ℝ) := A - t • B

end BoundaryDomains.Clock.Curve
