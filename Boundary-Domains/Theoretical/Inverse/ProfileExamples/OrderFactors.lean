import Theoretical.Inverse.OrderWindow.ExactHeight

/-! # The large odd factor changes the logarithm and leaves the two-adic order intact -/

noncomputable section
namespace BoundaryDomains.Joint

open Filter Topology Real Clock
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {L : Curve}
  {F : Coeff} {z c C : ℝ} {d j Q : ℕ}

theorem sparse_valuation (hj : 0 < j) :
    (2^j * (2^(j^3)+1) : ℕ).factorization 2 = j := by
  have hd : 2 ∣ (2:ℕ)^(j^3) := dvd_pow_self _ (by positivity)
  have ho : ¬2 ∣ ((2:ℕ)^(j^3)+1) := by
    rw [Nat.dvd_add_right hd]
    decide
  rw [Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd ho,
    Nat.add_zero]

theorem cubic_log_floor (j : ℕ) :
    (j:ℝ)^3 / 2 ≤ log ((2^j * (2^(j^3)+1) : ℕ):ℝ) := by
  have h : (1:ℝ)/2 ≤ log 2 := by
    have hi := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
    rw [one_div,log_inv] at hi
    linarith
  have hk : (2:ℕ)^(j^3) ≤ 2^j * (2^(j^3)+1) :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have ht := log_le_log (by positivity : 0 < (((2:ℕ)^(j^3):ℕ):ℝ))
    (Nat.cast_le.mpr hk)
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_pow] at ht
  linarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (j:ℝ)^3)]

end BoundaryDomains.Joint
