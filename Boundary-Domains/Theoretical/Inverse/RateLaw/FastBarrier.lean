import Theoretical.Inverse.RateLaw.PowerBarrier
import Theoretical.Inverse.RateLaw.LinearBarrier

/-! # Following the barrier up to the last available site -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {A B : Square d} {V J W : Type}

theorem Steps.fast {y : ℕ → ℝ} (hy : Steps n k (1/2) t y) (hk : 2 ≤ k) :
    (1/2:ℝ)^(3*k^n) ≤ 2*t := by
  have hl : (1/2:ℝ)^(3*k^n) ≤ barrier k n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le _ _)
  refine hl.trans ?_
  by_contra! h
  have ht : 0 ≤ t := by linarith [hy.first,(hy.interval n).1]
  have he (j : ℕ) (hj : j ≤ n) : barrier k j ≤ y j := by
    induction j with
    | zero =>
      rw [barrier_zero]
      have ha := barrier_anti hk (Nat.zero_le n)
      rw [barrier_zero] at ha
      linarith [hy.top]
    | succ j ih =>
      have hp := pow_le_pow_left₀ (barrier_positive k j).le (ih (by omega)) k
      linarith [hy.step j hj,barrier_step hk j,barrier_anti hk hj]
  linarith [he n le_rfl,hy.first]

end BoundaryDomains.Rates
