import Theoretical.Foundations.Corners.CornerLift

/-! # A lifted intertwining relation bounds a self-adjoint operator -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I : Type} {d m n b : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D P Q : Square d}

theorem powers_intertwine (h : A*B = B*C) (k : ℕ) : A^k*B = B*C^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ,Matrix.mul_assoc,h,← Matrix.mul_assoc,ih,Matrix.mul_assoc]

theorem lift_power (h : A*B = B*C) (hs : A*(B*D) = A)
    {k : ℕ} (hk : 0 < k) : A^k = B*C^k*D := by
  rw [← powers_intertwine h k,Matrix.mul_assoc]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [pow_succ,Matrix.mul_assoc,hs]

theorem lift_norm (ha : IsSelfAdjoint A) (h : A*B = B*C) (hs : A*(B*D) = A) :
    ‖A‖ ≤ ‖C‖ := by
  by_contra! hl
  have hp : 0 < ‖A‖ := (norm_nonneg _).trans_lt hl
  have hq := (div_lt_one hp).mpr hl
  have ht : 0 < ‖B‖*‖D‖+1 := by positivity
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr ht) hq
  have hu := (pow_le_pow_of_le_one (by positivity : 0 ≤ ‖C‖/‖A‖)
    hq.le (Nat.lt_two_pow_self (n := j)).le).trans_lt hj
  rw [div_pow,div_lt_div_iff₀ (by positivity) ht,one_mul] at hu
  have hi : ‖A‖^(2^j) ≤ ‖C‖^(2^j)*(‖B‖*‖D‖+1) := by
    rw [← ha.norm_pow_two_pow,lift_power h hs (by positivity : 0 < 2^j)]
    calc
      _ ≤ ‖B*C^(2^j)‖*‖D‖ := norm_mul_le _ _
      _ ≤ ‖B‖*‖C‖^(2^j)*‖D‖ := by
        exact mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (norm_pow_le' _ (by positivity)) (norm_nonneg _))) (norm_nonneg _)
      _ ≤ _ := by nlinarith [show 0 ≤ ‖C‖^(2^j) by positivity]
  exact hu.not_ge hi

end BoundaryDomains.Saturation
