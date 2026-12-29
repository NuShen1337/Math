import Statement.Inverse.Interpolation.InterpolateData
import Statement.Inverse.Neutral.Switchboard

/-! # A complex realization with one coordinate at each site -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

def phaseAt (x : ℝ) : ℂ := ⟨1-2*x,2*√(x*(1-x))⟩

def radius (x : ℝ) := (L.site x)^((L.p:ℝ)⁻¹)

def lines (v : Fin d → ℝ) : Square d := diagonal (fun i => (v i : ℂ))

def inputPhases (v : Fin d → ℝ) : Square d :=
  diagonal (fun i => phaseAt (L.radius (v i)))

def token (i : Fin d) : ℂ := if i.val % 2 = 0 then 1 else Complex.I

def parityCoin (d : ℕ) : Square d := diagonal token

def keep (i : Fin d) : ℂ := if i.val % 2 = 0 then 1 else 0

def cross (i : Fin d) : ℂ := if i.val % 2 = 0 then 0 else Complex.I

def errorValues (d : ℕ) (i : Fin d) := L.inputValues d (low i)-L.slow (L.inputValues d i)

end BoundaryDomains.Clock.Curve
