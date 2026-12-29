import Statement.Inverse.RateClock.LadderTerms

/-! # Extending an ordered spectral list by ones above its last index -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {A B : Square d} {V J W : Type}

def outer (a : Fin d → ℝ) (j : ℕ) : ℝ :=
  if h : j<d then a ⟨j,h⟩ else 1

def error (h : ℕ) (t : ℝ) := (2*h+1)*t

structure Descent (m d k : ℕ) (c t : ℝ) (y : ℕ → ℝ) : Prop where
  interval : ∀ j, 0 ≤ y j ∧ y j ≤ 1
  high : ∀ j, d ≤ j → 1-t ≤ y (j/m)
  low : ∀ j, j < d → |y (j/m)-c*y j^k| ≤ t

structure Steps (l k : ℕ) (c t : ℝ) (y : ℕ → ℝ) : Prop where
  interval : ∀ j, 0 ≤ y j ∧ y j ≤ 1
  top : 1-t ≤ y 0
  first : y l ≤ 2*t
  step : ∀ j < l, c*y j^k-t ≤ y (j+1)

end BoundaryDomains.Rates
