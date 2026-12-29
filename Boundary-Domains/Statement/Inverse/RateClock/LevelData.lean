import Statement.Inverse.RateClock.LadderData

/-! # Rational sites on successive levels of a complete tree -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {A B : Square d} {V J W : Type}

def level (m k : ℕ) (r : ℚ) : ℕ → ℕ → ℚ
  | 0, _ => 1
  | n+1, j => if j < m^n then r * (level m k r n j)^k else 1

def signal (m k : ℕ) (r : ℚ) (n : ℕ) : ℝ := level m k r n 0

def layer (h k : ℕ) (r : ℚ) (n : ℕ) (i : Fin (h+1)) (j : Fin ((radix h)^n)) : ℚ :=
  level (radix h) k r n (j.val/2^i.val)

end BoundaryDomains.Rates
