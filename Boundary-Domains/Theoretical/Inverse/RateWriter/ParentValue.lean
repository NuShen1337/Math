import Theoretical.Inverse.RateWriter.SiteCode

/-! # All sites other than zero have the required parent -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {A B : Square d} {V J W : Type}

theorem level_parent (hm : 0 < m) (k : ℕ) (r : ℚ) {j : ℕ} (hj : 0 < j)
    (hn : j < m^n) : level m k r n (j/m) = r * (level m k r n j)^k := by
  induction n with
  | zero => rw [pow_zero] at hn; omega
  | succ n ih =>
    rw [pow_succ,← Nat.div_lt_iff_lt_mul hm] at hn
    rw [level,ite_eq_left hn]
    suffices hs : level m k r n (j/m) = level m k r (n+1) j by rw [hs]
    rw [level]
    split
    · exact ih ‹_›
    · rename_i hj'
      cases n with
      | zero => rfl
      | succ n =>
        rw [pow_succ,← Nat.div_lt_iff_lt_mul hm] at hj'
        rw [level,ite_eq_right hj']

end BoundaryDomains.Rates
