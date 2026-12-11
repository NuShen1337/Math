import Theoretical.Quantum.OneQuerySpectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds

open scoped BigOperators

namespace NPOracle.PhaseGram

private theorem reciprocal_sine_near_zero (x : ℝ) (hx : 0 < x) (hhalf : x ≤ Real.pi / 2) :
    |(Real.sin x)⁻¹ - x⁻¹| ≤ Real.pi / 6 := by
  have hπ := Real.pi_pos
  have hsin := Real.sin_pos_of_pos_of_lt_pi hx (by linarith)
  have hsinx := Real.sin_le hx.le
  have h₀ : 0 ≤ (Real.sin x)⁻¹ - x⁻¹ := sub_nonneg.mpr (inv_anti₀ hsin hsinx)
  have h₁ : x - Real.sin x ≤ x ^ 3 / 6 := by
    have hd := le_of_abs_le (Real.abs_sub_sin_le x)
    rwa [abs_of_nonneg hx.le] at hd
  have hx₂ : x ≤ 2 := by linarith only [hhalf, Real.pi_le_four]
  have h₂ : x ^ 3 / 6 ≤ x ^ 2 / 3 := by
    nlinarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx₂)]
  have h₃ : x ^ 2 / 3 ≤ (Real.pi / 6) * (x * Real.sin x) := by
    have hl := Real.mul_le_sin hx.le hhalf
    calc
      _ = (Real.pi / 6 * x) * (2 / Real.pi * x) := by field_simp; ring
      _ ≤ (Real.pi / 6 * x) * Real.sin x := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = _ := by ring
  rw [abs_of_nonneg h₀, show (Real.sin x)⁻¹ - x⁻¹ = (x - Real.sin x) / (x * Real.sin x) by
    field_simp]
  exact (div_le_iff₀ (mul_pos hx hsin)).mpr (h₁.trans (h₂.trans h₃))

private theorem reciprocal_sine_two_poles (x : ℝ) (hx : 0 < x) (hπx : x < Real.pi) :
    |(Real.sin x)⁻¹ - (x⁻¹ + (Real.pi - x)⁻¹)| ≤ Real.pi / 6 + 2 / Real.pi := by
  have hπ := Real.pi_pos
  have lower (y : ℝ) (hy : 0 < y) (hhalf : y ≤ Real.pi / 2) :
      |(Real.sin y)⁻¹ - (y⁻¹ + (Real.pi - y)⁻¹)| ≤ Real.pi / 6 + 2 / Real.pi := by
    have hy' : Real.pi / 2 ≤ Real.pi - y := by linarith
    have hpos : 0 < Real.pi - y := by linarith
    have hinv : (Real.pi - y)⁻¹ ≤ 2 / Real.pi := by
      simpa [inv_div] using inv_anti₀ (by positivity : 0 < Real.pi / 2) hy'
    rw [show (Real.sin y)⁻¹ - (y⁻¹ + (Real.pi - y)⁻¹) =
      ((Real.sin y)⁻¹ - y⁻¹) - (Real.pi - y)⁻¹ by ring]
    exact (abs_sub _ _).trans (add_le_add (reciprocal_sine_near_zero y hy hhalf)
      (by rwa [abs_of_nonneg (inv_nonneg.mpr hpos.le)]))
  by_cases h : x ≤ Real.pi / 2
  · exact lower x hx h
  · have ht := lower (Real.pi - x) (by linarith) (by linarith)
    rw [Real.sin_pi_sub, sub_sub_cancel, add_comm] at ht
    exact ht

private noncomputable def halfAngle (n j : Nat) : ℝ := (2 * j + 1 : ℝ) * Real.pi / (2 * n)

private theorem half_angle_pos (n : Nat) (hn : 0 < n) (j : Nat) :
    0 < halfAngle n j := by unfold halfAngle; positivity

private theorem half_angle_lt_pi (n : Nat) {j : Nat} (hj : j < n) :
    halfAngle n j < Real.pi := by
  have hn : 0 < n := by omega
  have hk : (2 * j + 1 : ℝ) < 2 * n := by exact_mod_cast (show 2 * j + 1 < 2 * n by omega)
  unfold halfAngle
  apply (div_lt_iff₀ (by positivity)).mpr
  nlinarith only [mul_lt_mul_of_pos_right hk Real.pi_pos]

private theorem half_angle_reverse {n j : Nat} (hj : j < n) :
    halfAngle n (n - 1 - j) = Real.pi - halfAngle n j := by
  have hn : 0 < n := by omega
  have hre : ((n - 1 - j : Nat) : ℝ) = n - 1 - j := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    norm_num
  unfold halfAngle
  rw [hre]
  field_simp
  ring

private theorem half_angle_period (n j : Nat) (hn : 0 < n) :
    halfAngle n (n + j) = halfAngle n j + Real.pi := by
  unfold halfAngle
  push_cast
  field_simp
  ring

private theorem odd_harmonic (n : Nat) :
    (∑ j ∈ Finset.range n, (2 * j + 1 : ℝ)⁻¹) =
      (harmonic (2 * n) : ℝ) - (harmonic n : ℝ) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih,
      show 2 * (n + 1) = 2 * n + 1 + 1 by omega, harmonic_succ, harmonic_succ, harmonic_succ]
    simp only [Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    push_cast
    have htwo : (2 * ↑n + 1 + 1 : ℝ) = 2 * (↑n + 1) := by ring
    rw [htwo, mul_inv_rev]
    ring

private theorem odd_harmonic_log (n : Nat) (hn : 0 < n) :
    |(∑ j ∈ Finset.range n, (2 * j + 1 : ℝ)⁻¹) - Real.log (2 * n) / 2| ≤ 2 := by
  have hnR : (0 : ℝ) < n := by positivity
  have log_lower (k : Nat) (hk : 0 < k) : Real.log k ≤ (harmonic k : ℝ) := by
    have hkR : (0 : ℝ) < k := by positivity
    exact (Real.log_le_log hkR (by linarith : (k : ℝ) ≤ k + 1)).trans (by simpa using log_add_one_le_harmonic k)
  have h₀ : Real.log (2 * n) ≤ (harmonic (2 * n) : ℝ) := by
    exact_mod_cast log_lower (2 * n) (by omega)
  have h₁ : (harmonic (2 * n) : ℝ) ≤ 1 + Real.log (2 * n) := by
    exact_mod_cast harmonic_le_one_add_log (2 * n)
  have h₂ := log_lower n hn
  have h₃ := harmonic_le_one_add_log n
  have hlog := Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hnR.ne'
  have hlog₀ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog₁ : Real.log 2 ≤ 1 := by have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  rw [odd_harmonic, abs_le]
  constructor <;> linarith only [h₀, h₁, h₂, h₃, hlog, hlog₀, hlog₁]

private theorem half_sum_approximation (n : Nat) (hn : 0 < n) :
    |(∑ j ∈ Finset.range n, (Real.sin (halfAngle n j))⁻¹) -
      (4 * n / Real.pi : ℝ) * ∑ j ∈ Finset.range n, (2 * j + 1 : ℝ)⁻¹| ≤
        n * (Real.pi / 6 + 2 / Real.pi) := by
  have happrox : |∑ j ∈ Finset.range n, ((Real.sin (halfAngle n j))⁻¹ -
      ((halfAngle n j)⁻¹ + (Real.pi - halfAngle n j)⁻¹))| ≤ n * (Real.pi / 6 + 2 / Real.pi) := by
    calc
      _ ≤ ∑ j ∈ Finset.range n, |(Real.sin (halfAngle n j))⁻¹ -
          ((halfAngle n j)⁻¹ + (Real.pi - halfAngle n j)⁻¹)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range n, (Real.pi / 6 + 2 / Real.pi) := by
        apply Finset.sum_le_sum
        intro j hj
        exact reciprocal_sine_two_poles _ (half_angle_pos n hn j) (half_angle_lt_pi n (Finset.mem_range.mp hj))
      _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hmirror : (∑ j ∈ Finset.range n, (Real.pi - halfAngle n j)⁻¹) =
      ∑ j ∈ Finset.range n, (halfAngle n j)⁻¹ := by
    rw [← Finset.sum_range_reflect (fun j => (halfAngle n j)⁻¹) n]
    apply Finset.sum_congr rfl
    intro j hj
    rw [half_angle_reverse (Finset.mem_range.mp hj)]
  have hsum : (∑ j ∈ Finset.range n, (halfAngle n j)⁻¹) =
      (2 * n / Real.pi : ℝ) * ∑ j ∈ Finset.range n, (2 * j + 1 : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold halfAngle
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hmirror, hsum] at happrox
  convert happrox using 2
  ring

private theorem csc_sum_period (n : Nat) (hn : 0 < n) :
    (∑ j ∈ Finset.range (2 * n), |Real.sin (halfAngle n j)|⁻¹) =
      2 * ∑ j ∈ Finset.range n, (Real.sin (halfAngle n j))⁻¹ := by
  rw [two_mul, Finset.sum_range_add, two_mul]
  have he (j : Nat) (hj : j ∈ Finset.range n) :
      |Real.sin (halfAngle n j)|⁻¹ = (Real.sin (halfAngle n j))⁻¹ := by
    rw [abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (half_angle_pos n hn j)
      (half_angle_lt_pi n (Finset.mem_range.mp hj)))]
  have hp (j : Nat) (hj : j ∈ Finset.range n) :
      |Real.sin (halfAngle n (n + j))|⁻¹ = (Real.sin (halfAngle n j))⁻¹ := by
    rw [half_angle_period n j hn, Real.sin_add_pi, abs_neg, he j hj]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl he) (Finset.sum_congr rfl hp)

/-- A uniform error bound for the logarithmic main term of the one-query
cosecant sum. Dividing by the length gives the source's inverse-length remainder. -/
theorem one_query_cosecant_log_error (n : Nat) (hn : 0 < n) :
    |(∑ j ∈ Finset.range (2 * n), |Real.sin ((2 * j + 1 : ℝ) * Real.pi / (2 * n))|⁻¹) /
      (2 * n : ℝ) - (2 / Real.pi) * Real.log (2 * n)| ≤ Real.pi / 6 + 10 / Real.pi := by
  let H := ∑ j ∈ Finset.range n, (2 * j + 1 : ℝ)⁻¹
  let S := ∑ j ∈ Finset.range n, (Real.sin (halfAngle n j))⁻¹
  let C := Real.pi / 6 + 2 / Real.pi
  have hnR : (0 : ℝ) < n := by positivity
  have hs : |S - (4 * n / Real.pi : ℝ) * H| ≤ n * C := half_sum_approximation n hn
  have hh : |H - Real.log (2 * n) / 2| ≤ 2 := odd_harmonic_log n hn
  change |(∑ j ∈ Finset.range (2 * n), |Real.sin (halfAngle n j)|⁻¹) / (2 * n : ℝ) -
    (2 / Real.pi) * Real.log (2 * n)| ≤ _
  rw [csc_sum_period n hn]
  have he : (2 * S) / (2 * n : ℝ) - (2 / Real.pi) * Real.log (2 * n) =
      (S - (4 * n / Real.pi : ℝ) * H) / n + (4 / Real.pi) * (H - Real.log (2 * n) / 2) := by
    field_simp
    ring
  change |(2 * S) / (2 * n : ℝ) - (2 / Real.pi) * Real.log (2 * n)| ≤ _
  rw [he]
  calc
    _ ≤ |(S - (4 * n / Real.pi : ℝ) * H) / n| +
        |(4 / Real.pi) * (H - Real.log (2 * n) / 2)| := abs_add_le _ _
    _ ≤ C + (4 / Real.pi) * 2 := by
      rw [abs_div, abs_of_pos hnR, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 / Real.pi)]
      exact add_le_add ((div_le_iff₀ hnR).mpr (by simpa only [mul_comm C] using hs))
        (mul_le_mul_of_nonneg_left hh (by positivity))
    _ = _ := by dsimp [C]; ring

theorem one_query_gain_log_error {a : Nat} (heven : (a + 1) % 2 = 0) :
    |(1 / (a + 1) ^ 2 : ℝ) * ∑ j : Fin (a + 1), |Real.sin ((2 * j.val + 1 : ℝ) * Real.pi / (a + 1))|⁻¹ -
      (2 / Real.pi) * Real.log (a + 1) / (a + 1)| ≤ (Real.pi / 6 + 10 / Real.pi) / (a + 1) := by
  let n := (a + 1) / 2
  have hn : 0 < n := by dsimp [n]; omega
  have hlen : a + 1 = 2 * n := by dsimp [n]; omega
  have hreal : (↑a + 1 : ℝ) = 2 * (n : ℝ) := by exact_mod_cast hlen
  rw [Fin.sum_univ_eq_sum_range (fun j => |Real.sin ((2 * j + 1 : ℝ) * Real.pi / (a + 1))|⁻¹),
    hlen, hreal]
  let L : ℝ := 2 * n
  let S := ∑ j ∈ Finset.range (2 * n), |Real.sin ((2 * j + 1 : ℝ) * Real.pi / (2 * n))|⁻¹
  have hL : 0 < L := by dsimp [L]; positivity
  have h := div_le_div_of_nonneg_right (one_query_cosecant_log_error n hn) hL.le
  change |(1 / L^2) * S - (2 / Real.pi) * Real.log L / L| ≤ (Real.pi / 6 + 10 / Real.pi) / L
  have he : (1 / L^2) * S - (2 / Real.pi) * Real.log L / L =
      (S / L - (2 / Real.pi) * Real.log L) / L := by ring
  rw [he, abs_div, abs_of_pos hL]
  exact h

end NPOracle.PhaseGram
