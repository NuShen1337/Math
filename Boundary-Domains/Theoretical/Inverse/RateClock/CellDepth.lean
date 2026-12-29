import Statement.Inverse.RateClock.OrderedPath
import Mathlib.Data.Nat.Log

/-! # Addresses at the last site of each complete level -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {A B : Square d} {V J W : Type}

theorem radix_large (hh : 0 < h) : 1 < radix h :=
  one_lt_pow₀ (by decide) hh.ne'

theorem cell_parent (hm : 0 < m) (n : ℕ) : (m^(n+1)-1)/m = m^n-1 := by
  have hp : 0 < m^n := by positivity
  rw [pow_succ]
  apply le_antisymm
  · rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hm,show (m^n-1).succ=m^n by omega]
    exact Nat.sub_lt (by positivity) (by decide)
  · rw [Nat.le_div_iff_mul_le hm,Nat.sub_mul,one_mul]
    omega

theorem cell_inside (hm : 1 < m) (hd : 0 < d) (hn : n ≤ Nat.log m d) :
    m^n-1 < d := by
  have hv := (Nat.pow_le_pow_right (show 0 < m by omega) hn).trans (Nat.pow_log_le_self m hd.ne')
  omega

end BoundaryDomains.Rates
