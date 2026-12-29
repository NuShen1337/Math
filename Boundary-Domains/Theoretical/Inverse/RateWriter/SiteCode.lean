import Statement.Inverse.RateClock.LevelData

/-! # Every site belongs to the rational unit interval -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {A B : Square d} {V J W : Type}

theorem level_bounds (hr : 0 ≤ r) (hr' : r ≤ 1) (m k n j : ℕ) :
    0 ≤ level m k r n j ∧ level m k r n j ≤ 1 := by
  induction n with
  | zero => simp [level]
  | succ n ih =>
    rw [level]
    split
    · exact ⟨mul_nonneg hr (pow_nonneg ih.1 _),(mul_le_mul hr' (pow_le_one₀ ih.1 ih.2)
        (pow_nonneg ih.1 _) zero_le_one).trans_eq (one_mul _)⟩
    · simp

theorem level_high (hm : 0 < m) (k : ℕ) (r : ℚ) {j : ℕ} (hj : m^n ≤ j*m) :
    level m k r n j = 1 := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [pow_succ] at hj
    rw [level,ite_eq_right (le_of_mul_le_mul_right hj hm).not_gt]

end BoundaryDomains.Rates
