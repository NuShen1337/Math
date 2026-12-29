import Statement.Inverse.Grassmann.PlaneData

/-! # Cancelling the common powers in the frame count -/

noncomputable section
namespace BoundaryDomains.Phase

open Matrix Finset RootTable
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n k : ℕ} {K : Type} [Field K]

variable {q : ℕ}

theorem columns_split (q : ℕ) (h : k ≤ n) :
    columns q n k = (∏ i ∈ Finset.range k, q^i) * reduced q n k := by
  rw [columns,reduced,← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  rw [Nat.mul_sub_left_distrib,← pow_add,Nat.add_sub_of_le
    ((mem_range.mp hi).le.trans h),mul_one]

theorem reduced_pos (hq : 1 < q) (hk : k ≤ n) : 0 < reduced q n k := by
  refine prod_pos fun i hi => Nat.sub_pos_of_lt ?_
  exact one_lt_pow₀ hq (Nat.sub_pos_of_lt ((mem_range.mp hi).trans_le hk)).ne'

theorem reduced_upper (q n k : ℕ) : reduced q n k ≤ q^(n*k) := by
  by_cases h : q = 0
  · subst q
    by_cases hk : k = 0
    · simp [hk,reduced]
    have h₀ : reduced 0 n k = 0 := by
      apply prod_eq_zero (mem_range.mpr (Nat.pos_of_ne_zero hk))
      by_cases hn : n = 0 <;> simp [hn]
    rw [h₀]
    exact Nat.zero_le _
  have he : q^(n*k) = ∏ _i ∈ Finset.range k, q^n := by simp [pow_mul]
  rw [he]
  exact prod_le_prod fun i _ =>
    (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) (Nat.sub_le _ _))

theorem cancel_columns (hq : 1 < q) (hk : k ≤ n) {b : ℕ}
    (he : columns q n k = b * columns q k k) :
    reduced q n k = b * reduced q k k := by
  rw [columns_split q hk,columns_split q le_rfl,mul_left_comm b] at he
  exact Nat.eq_of_mul_eq_mul_left (prod_pos (fun i _ => pow_pos (Nat.zero_lt_of_lt hq) i)) he

theorem read_gaussian (hq : 1 < q) (hk : k ≤ n) {b : ℕ}
    (he : columns q n k = b * columns q k k) : b = gaussian q n k := by
  rw [gaussian,cancel_columns hq hk he,Nat.mul_div_cancel _ (reduced_pos hq le_rfl)]

end BoundaryDomains.Phase
