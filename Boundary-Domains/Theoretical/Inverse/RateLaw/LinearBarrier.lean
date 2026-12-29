import Theoretical.Inverse.RateClock.PathPrice

/-! # Accumulated error for the linear contraction -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {A B : Square d} {V J W : Type}

theorem Steps.linear {y : ℕ → ℝ} (hy : Steps n 1 c t y) (hc : 0 ≤ c) (hc' : c ≤ 1/2) :
    c^n ≤ 4*t := by
  have ht : 0 ≤ t := by linarith [hy.first,(hy.interval n).1]
  have he (j : ℕ) (hj : j ≤ n) : c^j ≤ y j + 2*t := by
    induction j with
    | zero => rw [pow_zero]; linarith [hy.top]
    | succ j ih =>
      have hs := hy.step j hj
      rw [pow_one] at hs
      rw [pow_succ']
      nlinarith [mul_le_mul_of_nonneg_left (ih (by omega)) hc]
  linarith [he n le_rfl,hy.first]

end BoundaryDomains.Rates
