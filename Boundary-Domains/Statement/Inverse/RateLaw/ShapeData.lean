import Statement.Inverse.RateClock.LevelData
import Statement.Inverse.RateClock.LadderTerms

/-! # The linear and polynomial maps and the two real size functions -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {A B : Square d} {V J W : Type}

def degree (u : Bool) (p : ℕ) := if u then radix p else 1

def ratio (u : Bool) (p : ℕ) : ℚ := if u then 1/2 else 1/(radix p:ℚ)

def list (u : Bool) (h p : ℕ) := ladder h (degree u p) (ratio u p)

def gauge (u : Bool) (t : ℝ) := if u then Real.log (1/t) else 1/t

def size (u : Bool) (s t : ℝ) := (gauge u t)^s

end BoundaryDomains.Rates
