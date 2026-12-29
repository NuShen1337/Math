import Statement.Inverse.RateClock.OrderedPath

/-! # A lower comparison sequence for the nonlinear recursion -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {A B : Square d} {V J W : Type}

def barrier (k j : ℕ) := (1/2:ℝ) ^ (3*k^j-2)

end BoundaryDomains.Rates
