import Theoretical.Inverse.RateLaw.DepthPower

/-! # Rounding up to the first complete tree -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {A B : Square d} {V J W : Type}

theorem pick_level (hm : 1 < m) (hx : 1 ≤ x) :
    ∃ n : ℕ, x ≤ (m:ℝ)^n ∧ (m:ℝ)^n ≤ (m:ℝ)*x := by
  have h₀ : 1 < (m:ℝ) := by exact_mod_cast hm
  have he : ∃ n : ℕ, x ≤ (m:ℝ)^n :=
    ((tendsto_pow_atTop_atTop_of_one_lt h₀).eventually (eventually_ge_atTop x)).exists
  refine ⟨Nat.find he,Nat.find_spec he,?_⟩
  cases hn : Nat.find he with
  | zero => rw [pow_zero]; exact one_le_mul_of_one_le_of_one_le h₀.le hx
  | succ k =>
    have hl := lt_of_not_ge (Nat.find_min he (show k < Nat.find he by omega))
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left hl.le (by positivity)

theorem pick_strict (hm : 1 < m) (ht : 0 < t) (he : t ≤ 1) :
    ∃ n : ℕ, 1/(m:ℝ)^n ≤ t ∧ (m:ℝ)^n ≤ (m:ℝ)/t := by
  have hp : 0 < m := by omega
  obtain ⟨n,hn,hl⟩ := pick_level hm ((one_le_div ht).mpr he)
  exact ⟨n,(one_div_le (by positivity) ht).mpr hn,by simpa [div_eq_mul_inv] using hl⟩

end BoundaryDomains.Rates
