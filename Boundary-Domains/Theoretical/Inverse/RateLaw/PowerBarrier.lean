import Statement.Inverse.RateClock.DepthData

/-! # An explicit sequence dominated by one quarter of the preceding power -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {A B : Square d} {V J W : Type}

theorem barrier_zero (k : ℕ) : barrier k 0 = 1/2 := by
  simp [barrier]

theorem barrier_positive (k j : ℕ) : 0 < barrier k j := by
  unfold barrier
  positivity

theorem barrier_anti (hk : 2 ≤ k) : Antitone (barrier k) := by
  intro i j hij
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le_sub_right
    (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by omega : 0 < k) hij)) 2)

theorem barrier_step (hk : 2 ≤ k) (j : ℕ) : 4*barrier k (j+1) ≤ (barrier k j)^k := by
  have hm : 0 < k := by omega
  have hp : 0 < k^j := by positivity
  have hl : (3*k^j-2)*k+2 ≤ 3*k^(j+1)-2 := by
    rw [Nat.sub_mul,pow_succ,← mul_assoc]
    have h₀ := Nat.mul_le_mul_right k (show 3 ≤ 3*k^j by omega)
    omega
  unfold barrier
  rw [← pow_mul]
  have he := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hl
  rw [pow_add (1/2:ℝ) _ 2] at he
  linarith

end BoundaryDomains.Rates
