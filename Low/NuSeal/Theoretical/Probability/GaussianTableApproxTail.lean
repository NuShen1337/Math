import Theoretical.Probability.GaussianTableApproxNormalization

/-! # Summable Gaussian tails beyond the original finite cutoff -/
namespace NuSeal.InnerMatrixScheme
open scoped BigOperators

noncomputable def gaussianWeight (n : Nat) (j : Int) : ℝ :=
  Real.exp (-gaussianExponent n j)

@[simp] theorem gaussianWeight_zero (n : Nat) : gaussianWeight n 0 = 1 := by
  simp [gaussianWeight, gaussianExponent]

@[simp] theorem gaussianWeight_neg (n : Nat) (j : Int) :
    gaussianWeight n (-j) = gaussianWeight n j := by
  simp [gaussianWeight, gaussianExponent]

theorem gaussianWeight_pos (n : Nat) (j : Int) : 0 < gaussianWeight n j := Real.exp_pos _

theorem gaussianExponent_cutoff (n s : Nat) (hn : 0 < n) :
    (n : ℝ) ^ 2 / 2 + s ≤ gaussianExponent n ((n ^ 2 + s : Nat) : Int) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold gaussianExponent
  push_cast
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ) ^ 2)).mpr
  nlinarith [sq_nonneg (s : ℝ)]

theorem gaussianWeight_cutoff_le (n s : Nat) (hn : 0 < n) :
    gaussianWeight n ((n ^ 2 + s : Nat) : Int) ≤
      Real.exp (-((n : ℝ) ^ 2 / 2)) * (Real.exp (-1)) ^ s := by
  have he := Real.exp_le_exp.mpr (neg_le_neg (gaussianExponent_cutoff n s hn))
  apply le_trans he
  rw [neg_add, Real.exp_add]
  exact le_of_eq (by congr 1; rw [← Real.exp_nat_mul]; congr 1; ring)

theorem exp_neg_one_le_half : Real.exp (-1) ≤ 1 / 2 := by
  have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) he

theorem gaussianWeight_cutoff_summable (n : Nat) (hn : 0 < n) :
    Summable (fun s : Nat => gaussianWeight n ((n ^ 2 + s : Nat) : Int)) := by
  apply Summable.of_nonneg_of_le (fun s => (gaussianWeight_pos _ _).le)
    (fun s => gaussianWeight_cutoff_le n s hn)
  exact (summable_geometric_of_lt_one (Real.exp_pos _).le
    (by linarith [exp_neg_one_le_half])).mul_left _

theorem gaussianWeight_cutoff_tsum_le (n : Nat) (hn : 0 < n) :
    (∑' s : Nat, gaussianWeight n ((n ^ 2 + s : Nat) : Int)) ≤
      2 * Real.exp (-((n : ℝ) ^ 2 / 2)) := by
  have hr : Real.exp (-1) < 1 := by linarith [exp_neg_one_le_half]
  have hs := (summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left
    (Real.exp (-((n : ℝ) ^ 2 / 2)))
  have h := Summable.tsum_le_tsum (fun s => gaussianWeight_cutoff_le n s hn)
    (gaussianWeight_cutoff_summable n hn) hs
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr] at h
  have hd : (1 - Real.exp (-1))⁻¹ ≤ (2 : ℝ) := by
    apply (inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - Real.exp (-1))).mpr
    linarith [exp_neg_one_le_half]
  nlinarith [mul_le_mul_of_nonneg_left hd (Real.exp_pos (-((n : ℝ) ^ 2 / 2))).le]

theorem gaussianWeight_nat_summable (n : Nat) (hn : 0 < n) :
    Summable (fun s : Nat => gaussianWeight n (s : Int)) := by
  apply (summable_nat_add_iff (n ^ 2)).mp
  simpa only [Nat.add_comm] using gaussianWeight_cutoff_summable n hn

theorem gaussianWeight_int_summable (n : Nat) (hn : 0 < n) :
    Summable (gaussianWeight n) := by
  apply Summable.of_nat_of_neg_add_one (gaussianWeight_nat_summable n hn)
  simp_rw [gaussianWeight_neg]
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).mpr (gaussianWeight_nat_summable n hn)

/-- Two-sided unnormalized mass strictly outside `[-n²,n²]`. -/
noncomputable def gaussianTail (n : Nat) : ℝ :=
  2 * ∑' s : Nat, gaussianWeight n ((n ^ 2 + (s + 1) : Nat) : Int)

theorem gaussianTail_nonneg (n : Nat) : 0 ≤ gaussianTail n := by
  unfold gaussianTail
  exact mul_nonneg (by norm_num) (tsum_nonneg (fun s => (gaussianWeight_pos _ _).le))

theorem gaussianTail_le (n : Nat) (hn : 0 < n) :
    gaussianTail n ≤ 4 * Real.exp (-((n : ℝ) ^ 2 / 2)) := by
  have hs := gaussianWeight_cutoff_summable n hn
  have he := hs.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, Nat.add_zero] at he
  have ht := gaussianWeight_cutoff_tsum_le n hn
  have hpos := gaussianWeight_pos n ((n ^ 2 : Nat) : Int)
  unfold gaussianTail
  linarith

theorem exp_neg_nat_le_inverse_two_pow (k : Nat) :
    Real.exp (-(k : ℝ)) ≤ 1 / (2 : ℝ) ^ k := by
  have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) he k
  rw [← Real.exp_nat_mul, mul_one] at hp
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) hp

/-- The original cutoff has ample margin already for `n ≥ 16`, much weaker
than the construction's preserved lower bound `n ≥ 2^20`. -/
theorem gaussianTail_small (n : Nat) (hn : 16 ≤ n) :
    gaussianTail n ≤ 1 / (4 * (2 : ℝ) ^ (4 * n)) := by
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hquad : ((4 * n + 4 : Nat) : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    push_cast
    nlinarith
  have he : Real.exp (-((n : ℝ) ^ 2 / 2)) ≤ 1 / (2 : ℝ) ^ (4 * n + 4) :=
    (Real.exp_le_exp.mpr (neg_le_neg hquad)).trans (exp_neg_nat_le_inverse_two_pow _)
  apply (gaussianTail_le n (by omega)).trans
  calc
    _ ≤ 4 * (1 / (2 : ℝ) ^ (4 * n + 4)) := mul_le_mul_of_nonneg_left he (by norm_num)
    _ = 1 / (4 * (2 : ℝ) ^ (4 * n)) := by rw [pow_add]; ring

end NuSeal.InnerMatrixScheme
