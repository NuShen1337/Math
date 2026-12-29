import Statement.Bounds.Schur.HeightData

/-! # A determinant bound using the permutation expansion -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix Finset
open scoped Matrix ComplexOrder
variable {V : Type} {M : Data V} {k i j : V}

theorem count_permutations {m n : ℕ} (hm : m ≤ n+1) :
    (m.factorial:ℝ) ≤ 2^((n+1)*(n+1)) := by
  suffices m.factorial ≤ 2^((n+1)*(n+1)) by exact_mod_cast this
  rw [pow_mul]
  refine (Nat.factorial_le_pow m).trans ?_
  exact (Nat.pow_le_pow_left (hm.trans Nat.lt_two_pow_self.le) m).trans
    (Nat.pow_le_pow_right (by positivity) hm)

variable {J : Type} [DecidableEq J] [Fintype J]

theorem factorial_bound {R : ℕ} (A : Matrix J J ℂ)
    (ha : ∀ i j, ‖A i j‖ ≤ (2:ℝ)^R) :
    ‖A.det‖ ≤ (Fintype.card J).factorial * (2:ℝ)^(Fintype.card J * R) := by
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm J, (2:ℝ)^(Fintype.card J * R) := by
      refine Finset.sum_le_sum fun σ _ => ?_
      have hs : ‖Equiv.Perm.sign σ • (∏ i, A (σ i) i)‖ = ‖∏ i, A (σ i) i‖ := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs <;> simp [hs]
      rw [hs,norm_prod]
      calc
        _ ≤ ∏ _ : J, (2:ℝ)^R :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => ha _ i)
        _ = _ := by rw [prod_const,card_univ,← pow_mul,mul_comm R]
    _ = _ := by rw [sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul]

theorem minor_bound {n L : ℕ} (A : Matrix J J ℂ)
    (hj : Fintype.card J ≤ n+1) (ha : ∀ i j, ‖A i j‖ ≤ 2^(entryExp n L)) :
    ‖A.det‖ ≤ (2:ℝ)^minorExp n L := by
  rw [minorExp,pow_add,mul_comm (entryExp n L)]
  refine (factorial_bound A ha).trans ?_
  exact mul_le_mul (count_permutations hj)
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hj)) (by positivity) (by positivity)

end BoundaryDomains.Bounds.Schur
