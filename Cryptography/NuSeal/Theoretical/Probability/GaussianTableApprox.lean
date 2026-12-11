import Theoretical.Encryption.InnerMatrixSchemeNoise
import MathlibImports

/-! # Quantitative approximation of the original rational Gaussian table

The Taylor polynomial and ties-up rounding here are exactly the executable
operations from `InnerMatrixSchemeNoise`, not an idealized replacement.
-/
set_option maxHeartbeats 2000000
namespace NuSeal.InnerMatrixScheme
open scoped BigOperators

noncomputable def expPartialReal (terms : Nat) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (terms + 1), x ^ i / (Nat.factorial i : ℝ)

theorem expPartial_cast (terms : Nat) (x : ℚ) :
    (expPartial terms x : ℝ) = expPartialReal terms x := by
  simp [expPartial, expPartialReal]

theorem expPartialReal_one_le (terms : Nat) {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ expPartialReal terms x := by
  have h := Finset.single_le_sum (f := fun i : Nat => x ^ i / (i.factorial : ℝ))
    (s := Finset.range (terms + 1)) (a := 0) (fun i _ => by positivity) (by simp)
  simpa [expPartialReal] using h

theorem expPartialReal_le_exp (terms : Nat) {x : ℝ} (hx : 0 ≤ x) :
    expPartialReal terms x ≤ Real.exp x := Real.sum_le_exp_of_nonneg hx _

theorem exp_eq_tsum_factorial (x : ℝ) :
    Real.exp x = ∑' i : Nat, x ^ i / (i.factorial : ℝ) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- A dyadic Markov bound on the exponential series tail, with no factorial
asymptotics or new analytic assumption. -/
theorem expPartialReal_remainder (terms : Nat) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.exp x - expPartialReal terms x ∧
      Real.exp x - expPartialReal terms x ≤ Real.exp (2 * x) / 2 ^ terms := by
  constructor
  · exact sub_nonneg.mpr (expPartialReal_le_exp terms hx)
  have hs := Real.summable_pow_div_factorial x
  have hs2 := Real.summable_pow_div_factorial (2 * x)
  have ht := (summable_nat_add_iff (terms + 1)).mpr hs
  have ht2 := (summable_nat_add_iff (terms + 1)).mpr hs2
  have heq := hs.sum_add_tsum_nat_add (terms + 1)
  have heq2 := hs2.sum_add_tsum_nat_add (terms + 1)
  rw [← exp_eq_tsum_factorial] at heq heq2
  have htail : (∑' i : Nat, x ^ (i + (terms + 1)) /
      ((i + (terms + 1)).factorial : ℝ)) ≤
      (∑' i : Nat, (2 * x) ^ (i + (terms + 1)) /
      ((i + (terms + 1)).factorial : ℝ)) / 2 ^ terms := by
    rw [← tsum_div_const]
    apply Summable.tsum_le_tsum _ ht (ht2.div_const _)
    intro i
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ terms)).mpr
    have hp : (2 : ℝ) ^ terms ≤ 2 ^ (i + (terms + 1)) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hm := mul_le_mul_of_nonneg_right hp
      (show 0 ≤ x ^ (i + (terms + 1)) / ((i + (terms + 1)).factorial : ℝ) by positivity)
    simpa only [mul_pow, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hm
  have htail2 : (∑' i : Nat, (2 * x) ^ (i + (terms + 1)) /
      ((i + (terms + 1)).factorial : ℝ)) ≤ Real.exp (2 * x) := by
    have hnonneg : 0 ≤ ∑ i ∈ Finset.range (terms + 1),
        (2 * x) ^ i / (i.factorial : ℝ) := Finset.sum_nonneg (fun i _ => by positivity)
    linarith
  have hdiv := div_le_div_of_nonneg_right htail2 (by positivity : (0 : ℝ) ≤ 2 ^ terms)
  unfold expPartialReal
  linarith

/-- Nearest-integer rounding, including the prescribed upper tie, loses at most
one half in absolute value. -/
theorem nearestTiesUp_error {x : ℚ} (hx : 0 ≤ x) :
    |(nearestTiesUp x : ℝ) - (x : ℝ)| ≤ 1 / 2 := by
  have hlo := Nat.floor_le (show (0 : ℚ) ≤ x + 1 / 2 by linarith)
  have hhi := Nat.lt_floor_add_one (x + 1 / 2)
  have hlo' : (nearestTiesUp x : ℝ) ≤ (x : ℝ) + 1 / 2 := by
    unfold nearestTiesUp
    simpa only [Rat.cast_natCast, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr hlo
  have hhi' : (x : ℝ) + 1 / 2 < (nearestTiesUp x : ℝ) + 1 := by
    unfold nearestTiesUp
    simpa only [Rat.cast_natCast, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr hhi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The exponent in the original ideal discrete Gaussian. -/
noncomputable def gaussianExponent (n : Nat) (j : Int) : ℝ :=
  (j : ℝ) ^ 2 / (2 * (n : ℝ) ^ 2)

noncomputable def idealTableWeight (c : Config) (j : Fin c.tableEntries) : ℝ :=
  Real.exp (-gaussianExponent c.n (tableInteger c j))

theorem tableInteger_bounds (c : Config) (j : Fin c.tableEntries) :
    -((c.n ^ 2 : Nat) : Int) ≤ tableInteger c j ∧
      tableInteger c j ≤ ((c.n ^ 2 : Nat) : Int) := by
  have hj := j.isLt
  unfold Config.tableEntries at hj
  unfold tableInteger
  omega

theorem gaussianExponent_nonneg (n : Nat) (j : Int) : 0 ≤ gaussianExponent n j := by
  unfold gaussianExponent
  positivity

theorem tableExponent_le (c : Config) (j : Fin c.tableEntries) :
    gaussianExponent c.n (tableInteger c j) ≤ (c.n : ℝ) ^ 2 / 2 := by
  by_cases hn : c.n = 0
  · simp [gaussianExponent, hn]
  have hn' : (0 : ℝ) < c.n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hb := tableInteger_bounds c j
  have hlo : -((c.n : ℝ) ^ 2) ≤ (tableInteger c j : ℝ) := by exact_mod_cast hb.1
  have hhi : (tableInteger c j : ℝ) ≤ (c.n : ℝ) ^ 2 := by exact_mod_cast hb.2
  unfold gaussianExponent
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (c.n : ℝ) ^ 2)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ (c.n : ℝ) ^ 2 +
    (tableInteger c j : ℝ) by linarith)]

theorem gaussianExponent_cast (c : Config) (j : Fin c.tableEntries) :
    (((tableInteger c j : ℚ) ^ 2 / (2 * (c.n : ℚ) ^ 2) : ℚ) : ℝ) =
      gaussianExponent c.n (tableInteger c j) := by
  simp [gaussianExponent]

theorem exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h := Real.exp_bound' (x := 1) (by norm_num) (by norm_num) (n := 1) (by norm_num)
  norm_num at h ⊢
  exact h

theorem exp_nat_le_two_pow (k : Nat) : Real.exp k ≤ (2 : ℝ) ^ (2 * k) := by
  have h := pow_le_pow_left₀ (Real.exp_nonneg 1)
    (show Real.exp 1 ≤ (2 : ℝ) ^ 2 by linarith [exp_one_le_three]) k
  simpa only [← Real.exp_nat_mul, mul_one, ← pow_mul] using h

/-- Inversion does not magnify the absolute Taylor error because both
positive quantities being inverted are at least one. -/
theorem reciprocal_expPartialReal_error (terms : Nat) {x : ℝ} (hx : 0 ≤ x) :
    |1 / expPartialReal terms x - Real.exp (-x)| ≤ Real.exp (2 * x) / 2 ^ terms := by
  have hs := expPartialReal_one_le terms hx
  have he := expPartialReal_le_exp terms hx
  have hsp : 0 < expPartialReal terms x := by linarith
  have hep := Real.exp_pos x
  have hei : 1 ≤ Real.exp x := hs.trans he
  rw [Real.exp_neg, ← one_div]
  have hi : 1 / Real.exp x ≤ 1 / expPartialReal terms x :=
    one_div_le_one_div_of_le hsp he
  rw [abs_of_nonneg (sub_nonneg.mpr hi)]
  apply le_trans _ (expPartialReal_remainder terms hx).2
  have hprod : 1 ≤ expPartialReal terms x * Real.exp x := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hei)]
  have herr := mul_le_mul_of_nonneg_left hprod (sub_nonneg.mpr he)
  apply (le_of_mul_le_mul_right (a := Real.exp x * expPartialReal terms x) _
    (mul_pos hep hsp))
  have hid : (1 / expPartialReal terms x - 1 / Real.exp x) *
      (Real.exp x * expPartialReal terms x) = Real.exp x - expPartialReal terms x := by
    field_simp
  rw [hid]
  nlinarith [herr]

/-- A coarse bound deliberately leaves a large margin in the original choice
`F = 16 n² + 4 L + 32`. -/
theorem scaled_reciprocal_table_error (c : Config) (j : Fin c.tableEntries) :
    |(2 : ℝ) ^ c.tablePrecision /
      expPartialReal c.tableTerms (gaussianExponent c.n (tableInteger c j)) -
      (2 : ℝ) ^ c.tablePrecision * idealTableWeight c j| ≤ 1 / 2 := by
  let x := gaussianExponent c.n (tableInteger c j)
  have hx : 0 ≤ x := gaussianExponent_nonneg _ _
  have hxe : 2 * x ≤ (c.n : ℝ) ^ 2 := by linarith [tableExponent_le c j]
  have hexp : Real.exp (2 * x) ≤ (2 : ℝ) ^ (2 * c.n ^ 2) := by
    apply le_trans (Real.exp_le_exp.mpr hxe)
    have h := exp_nat_le_two_pow (c.n ^ 2)
    norm_cast at h ⊢
  have hprec : c.tablePrecision + 2 * c.n ^ 2 + 1 ≤ c.tableTerms := by
    unfold Config.tableTerms
    omega
  have hp : (2 : ℝ) ^ (c.tablePrecision + 2 * c.n ^ 2 + 1) ≤ 2 ^ c.tableTerms :=
    pow_le_pow_right₀ (by norm_num) hprec
  have herr := mul_le_mul_of_nonneg_left (reciprocal_expPartialReal_error c.tableTerms hx)
    (show (0 : ℝ) ≤ 2 ^ c.tablePrecision by positivity)
  have hm := mul_le_mul_of_nonneg_left hexp (show (0 : ℝ) ≤ 2 ^ c.tablePrecision by positivity)
  have hd := div_le_div_of_nonneg_right hm (show (0 : ℝ) ≤ 2 ^ c.tableTerms by positivity)
  calc
    _ = (2 : ℝ) ^ c.tablePrecision *
        |1 / expPartialReal c.tableTerms x - Real.exp (-x)| := by
      rw [← abs_of_nonneg (show (0 : ℝ) ≤ 2 ^ c.tablePrecision by positivity), ← abs_mul]
      congr 1
      simp [idealTableWeight, x, mul_sub, div_eq_mul_inv]
    _ ≤ (2 : ℝ) ^ c.tablePrecision * (Real.exp (2 * x) / 2 ^ c.tableTerms) := herr
    _ ≤ ((2 : ℝ) ^ c.tablePrecision * 2 ^ (2 * c.n ^ 2)) / 2 ^ c.tableTerms := by
      simpa only [mul_div_assoc] using hd
    _ ≤ 1 / 2 := by
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ c.tableTerms)).mpr
      rw [pow_add, pow_add, pow_one] at hp
      nlinarith

/-- Each actual integer table weight differs by at most one from the scaled
ideal Gaussian weight. One half is rounding and one half is Taylor error. -/
theorem tableWeight_error (c : Config) (j : Fin c.tableEntries) :
    |(tableWeight c j : ℝ) - (2 : ℝ) ^ c.tablePrecision * idealTableWeight c j| ≤ 1 := by
  let x : ℚ := (tableInteger c j : ℚ) ^ 2 / (2 * (c.n : ℚ) ^ 2)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hs : 0 < expPartial c.tableTerms x := by
    have h := expPartialReal_one_le c.tableTerms (show (0 : ℝ) ≤ (x : ℝ) by exact_mod_cast hx)
    rw [← expPartial_cast] at h
    have h' : (0 : ℝ) < (expPartial c.tableTerms x : ℝ) := by linarith
    exact_mod_cast h'
  have hr := nearestTiesUp_error (show (0 : ℚ) ≤ 2 ^ c.tablePrecision / expPartial c.tableTerms x by positivity)
  have ht := scaled_reciprocal_table_error c j
  have he : ((2 ^ c.tablePrecision / expPartial c.tableTerms x : ℚ) : ℝ) =
      (2 : ℝ) ^ c.tablePrecision /
        expPartialReal c.tableTerms (gaussianExponent c.n (tableInteger c j)) := by
    rw [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, expPartial_cast]
    rw [show (x : ℝ) = gaussianExponent c.n (tableInteger c j) from gaussianExponent_cast c j]
  rw [he] at hr
  change |(tableWeight c j : ℝ) - _| ≤ 1
  have htri := abs_sub_le (tableWeight c j : ℝ)
    ((2 : ℝ) ^ c.tablePrecision / expPartialReal c.tableTerms (gaussianExponent c.n (tableInteger c j)))
    ((2 : ℝ) ^ c.tablePrecision * idealTableWeight c j)
  change |(tableWeight c j : ℝ) - _| ≤ 1 / 2 at hr
  linarith

end NuSeal.InnerMatrixScheme
