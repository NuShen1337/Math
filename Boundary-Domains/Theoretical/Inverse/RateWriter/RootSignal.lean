import Theoretical.Inverse.RateWriter.SiteCode

/-! # The value of the exceptional site after a prescribed number of iterations -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {A B : Square d} {V J W : Type}

theorem signal_zero (m k : ℕ) (r : ℚ) : signal m k r 0 = 1 := by
  simp [signal,level]

theorem signal_next (hm : 0 < m) (k : ℕ) (r : ℚ) (n : ℕ) :
    signal m k r (n+1) = (r:ℝ) * signal m k r n ^ k := by
  simp [signal,level,pow_pos hm]

theorem signal_range (hr : 0 ≤ r) (hr' : r ≤ 1) (m k n : ℕ) :
    0 ≤ signal m k r n ∧ signal m k r n ≤ 1 := by
  unfold signal
  exact_mod_cast level_bounds hr hr' m k n 0

theorem signal_positive (hm : 0 < m) (hr : 0 < r) (k n : ℕ) :
    0 < signal m k r n := by
  induction n with
  | zero => rw [signal_zero]; exact one_pos
  | succ n ih =>
    rw [signal_next hm]
    positivity

end BoundaryDomains.Rates
