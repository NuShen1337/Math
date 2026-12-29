import Statement.Inverse.SoftReward.SoftPayData

/-! # The dyadic tolerance absorbs all forbidden pairs -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : Game n q}

theorem tau_bounds (n : ℕ) : 0 < tau n ∧ tau n ≤ 1/4 := by
  have h : (4:ℚ) ≤ 2^(n+2) := by
    rw [pow_add]
    linarith [one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2) (n:=n)]
  exact ⟨by unfold tau; positivity,one_div_le_one_div_of_le (by norm_num) h⟩

theorem Game.size_error (G : Game n q) : G.cross.card * (tau n:ℝ)^2 ≤ 1/16 := by
  have ha : (G.cross.card:ℝ) ≤ (n:ℝ)^2 := by
    exact_mod_cast (show G.cross.card ≤ n^2 by
      simpa [Fintype.card_prod,pow_two] using card_le_univ G.cross)
  have hb : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
  have hv : (n:ℝ) * tau n ≤ 1/4 := by
    unfold tau
    push_cast
    rw [pow_add]
    field_simp
    linarith
  have hp : 0 < (tau n:ℝ) := by exact_mod_cast (tau_bounds n).1
  refine (mul_le_mul_of_nonneg_right ha (sq_nonneg _)).trans ?_
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) hv 2).trans (by norm_num)

end BoundaryDomains.Payment
