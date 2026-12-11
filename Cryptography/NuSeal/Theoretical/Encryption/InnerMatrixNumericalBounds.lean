import Theoretical.Encryption.InnerMatrixScheme
import MathlibImports

/-!
# Original §4.3 numerical decryption budget

The estimates below concern the exact compiler-generated dimensions, the original
quarter-modulus Gaussian tail, and the finite sampler's original 2^(-4n) budget.
They assume no numerical inequality or substitute parameter instance.
-/
set_option maxRecDepth 4096
namespace NuSeal.InnerMatrixScheme
open Compiler

/-- The constants displayed in §4.3 fit the original dyadic dimension. -/
theorem numerical_offset_le_two_pow (b : Nat) (hb : 20 ≤ b) :
    2 * (1091 * b + 98019) ≤ 2 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b hb ih => rw [pow_succ]; nlinarith

/-- The real base-two logarithm is exactly the compiler's integer bit exponent. -/
theorem ofCompiler_logb (p : Compiler.Parameters) :
    Real.logb 2 ((Config.ofCompiler p).n : ℝ) = p.b := by
  change Real.logb 2 (p.n : ℝ) = p.b
  rw [parameter_n_eq_two_pow, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow]
  simp

/-- Original squared secret-length budget, including the extra scalar error. -/
theorem ofCompiler_K0_bound (p : Compiler.Parameters) :
    1 + (Config.ofCompiler p).K0 ≤ p.n * (1091 * p.b + 98019) := by
  have hr := parameter_radius_square_bound p
  have hn := parameter_n_pos p
  have hm : 2 ≤ (Config.ofCompiler p).m := by
    change 2 ≤ p.n * (2 * p.b + 5 + 4)
    nlinarith
  have hh : 1 + (Config.ofCompiler p).h ≤ (Config.ofCompiler p).m := by
    unfold Config.h
    omega
  change 1 + ((Config.ofCompiler p).h + p.radius ^ 2) ≤ _
  change 1 + (Config.ofCompiler p).h ≤ p.n * (2 * p.b + 5 + 4) at hh
  nlinarith

/-- The total number of original independent error coordinates is at most n². -/
theorem ofCompiler_noise_count_bound (p : Compiler.Parameters) :
    (Config.ofCompiler p).m + (Config.ofCompiler p).k + 1 ≤ p.n ^ 2 := by
  have hc := parameter_coefficient_bound p
  have hn := parameter_n_pos p
  have hb := (parameter_log_budgets p).1
  change p.n * (2 * p.b + 5 + 4) + p.coefficientCount + 1 ≤ _
  have ho : 3 * p.b + 100 ≤ p.n := by omega
  have hmul := Nat.mul_le_mul_left p.n ho
  nlinarith

/-- The source's displayed denominator has ample room at the minimum dimension. -/
theorem ofCompiler_source_exponent_ge_four (p : Compiler.Parameters) :
    4 ≤ 9 * (p.n : ℝ) / (4 * (1091 * (p.b : ℝ) + 98019)) := by
  have hd : (0 : ℝ) < 4 * (1091 * (p.b : ℝ) + 98019) := by positivity
  have h := numerical_offset_le_two_pow p.b (parameter_b_min p)
  rw [← parameter_n_eq_two_pow] at h
  have hh : (2 : ℝ) * (1091 * (p.b : ℝ) + 98019) ≤ p.n := by exact_mod_cast h
  apply (le_div_iff₀ hd).mpr
  nlinarith

/-- An elementary exponential estimate, proved from exp(1) ≥ 2. -/
theorem numerical_exp_neg_four_le : 2 * Real.exp (-4) ≤ (1 : ℝ) / 8 := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) he 4
  have he4 : (16 : ℝ) ≤ Real.exp 4 := by
    rw [← Real.exp_nat_mul] at hp
    norm_num at hp ⊢
    exact hp
  have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 16) he4
  rw [Real.exp_neg, ← one_div]
  linarith

/-- The original quarter-modulus Gaussian exponent dominates the displayed
§4.3 intermediate exponent, with the actual generated modulus and radius. -/
theorem ofCompiler_original_exponent_bound (p : Compiler.Parameters) :
    9 * (p.n : ℝ) / (4 * (1091 * (p.b : ℝ) + 98019)) ≤
      (((p.q : ℝ) - 1) / 4) ^ 2 /
        (2 * (p.n : ℝ) ^ 2 * (1 + ((Config.ofCompiler p).K0 : ℝ))) := by
  have hn : (0 : ℝ) < p.n := by exact_mod_cast parameter_n_pos p
  have hD : (0 : ℝ) < 1091 * (p.b : ℝ) + 98019 := by positivity
  have hqNat : 16 * p.n ^ 2 + 1 ≤ p.q := by
    have h := (parameter_prime_interval p).1
    omega
  have hq : 16 * (p.n : ℝ) ^ 2 ≤ (p.q : ℝ) - 1 := by
    have hh : 16 * (p.n : ℝ) ^ 2 + 1 ≤ p.q := by exact_mod_cast hqNat
    linarith
  have hK : 1 + ((Config.ofCompiler p).K0 : ℝ) ≤
      (p.n : ℝ) * (1091 * (p.b : ℝ) + 98019) := by
    exact_mod_cast ofCompiler_K0_bound p
  have hnum : (4 * (p.n : ℝ) ^ 2) ^ 2 ≤ (((p.q : ℝ) - 1) / 4) ^ 2 := by
    have h : 4 * (p.n : ℝ) ^ 2 ≤ ((p.q : ℝ) - 1) / 4 := by linarith
    exact pow_le_pow_left₀ (by positivity) h 2
  have hden : 2 * (p.n : ℝ) ^ 2 * (1 + ((Config.ofCompiler p).K0 : ℝ)) ≤
      2 * (p.n : ℝ) ^ 2 * ((p.n : ℝ) * (1091 * (p.b : ℝ) + 98019)) :=
    mul_le_mul_of_nonneg_left hK (by positivity)
  calc
    9 * (p.n : ℝ) / (4 * (1091 * (p.b : ℝ) + 98019)) ≤
        8 * (p.n : ℝ) / (1091 * (p.b : ℝ) + 98019) := by
      apply (div_le_div_iff₀ (by positivity) hD).mpr
      nlinarith
    _ = (4 * (p.n : ℝ) ^ 2) ^ 2 /
        (2 * (p.n : ℝ) ^ 2 * ((p.n : ℝ) * (1091 * (p.b : ℝ) + 98019))) := by
      field_simp
      ring
    _ ≤ _ := div_le_div₀ (by positivity) hnum (by positivity) hden

/-- A finite tensor-product error budget is small using only an integer count
bound. Here 2^(-4n) is written as the inverse of the natural power. -/
theorem numerical_coordinate_error_bound (n count : Nat) (hn : 2 ≤ n)
    (hc : count ≤ n ^ 2) :
    (count : ℝ) * ((2 : ℝ) ^ (4 * n))⁻¹ < 1 / 8 := by
  have hcR : (count : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hc
  have hnPow : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hsq : (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * n) := by
    calc
      (n : ℝ) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := pow_le_pow_left₀ (by positivity) hnPow 2
      _ = (2 : ℝ) ^ (2 * n) := by rw [← pow_mul, Nat.mul_comm n 2]
  have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by
    calc
      (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    (count : ℝ) * ((2 : ℝ) ^ (4 * n))⁻¹ ≤
        (2 : ℝ) ^ (2 * n) * ((2 : ℝ) ^ (4 * n))⁻¹ :=
      mul_le_mul_of_nonneg_right (hcR.trans hsq) (by positivity)
    _ = 1 / (2 : ℝ) ^ (2 * n) := by
      rw [show 4 * n = 2 * n + 2 * n by omega, pow_add]
      field_simp
    _ < 1 / 8 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)

/-- The literal source intermediate, with its integer exponent identified with
log₂n, is strictly below one quarter for every generated compiler parameter. -/
theorem ofCompiler_source_noise_budget_lt_quarter (p : Compiler.Parameters) :
    2 * Real.exp (-(9 * (p.n : ℝ) /
        (4 * (1091 * Real.logb 2 (p.n : ℝ) + 98019)))) +
      (((Config.ofCompiler p).m + (Config.ofCompiler p).k + 1 : Nat) : ℝ) *
        ((2 : ℝ) ^ (4 * p.n))⁻¹ < 1 / 4 := by
  have hb : Real.logb 2 (p.n : ℝ) = p.b := ofCompiler_logb p
  rw [hb]
  have he := Real.exp_le_exp.mpr (neg_le_neg (ofCompiler_source_exponent_ge_four p))
  have ht : 2 * Real.exp (-(9 * (p.n : ℝ) / (4 * (1091 * (p.b : ℝ) + 98019)))) ≤
      (1 : ℝ) / 8 := by nlinarith [numerical_exp_neg_four_le]
  have hc := numerical_coordinate_error_bound p.n
    ((Config.ofCompiler p).m + (Config.ofCompiler p).k + 1)
    (by have := parameter_n_min p; norm_num at this; omega)
    (ofCompiler_noise_count_bound p)
  linarith

/-- Exact original §4.3 numerical reliability budget. No caller-side numerical
budget, enlarged dimension, or asymptotic hypothesis is assumed. -/
theorem ofCompiler_original_noise_budget_lt_quarter (p : Compiler.Parameters) :
    2 * Real.exp (-((((Config.ofCompiler p).q : ℝ) - 1) / 4) ^ 2 /
        (2 * ((Config.ofCompiler p).n : ℝ) ^ 2 *
          (1 + ((Config.ofCompiler p).K0 : ℝ)))) +
      (((Config.ofCompiler p).m + (Config.ofCompiler p).k + 1 : Nat) : ℝ) *
        ((2 : ℝ) ^ (4 * (Config.ofCompiler p).n))⁻¹ < 1 / 4 := by
  have he := Real.exp_le_exp.mpr (neg_le_neg (ofCompiler_original_exponent_bound p))
  have hb : Real.logb 2 (p.n : ℝ) = p.b := ofCompiler_logb p
  have hs := ofCompiler_source_noise_budget_lt_quarter p
  rw [hb] at hs
  change 2 * Real.exp (-(((p.q : ℝ) - 1) / 4) ^ 2 /
      (2 * (p.n : ℝ) ^ 2 * (1 + ((Config.ofCompiler p).K0 : ℝ)))) + _ < _
  rw [neg_div]
  change 2 * Real.exp (-((((p.q : ℝ) - 1) / 4) ^ 2 /
      (2 * (p.n : ℝ) ^ 2 * (1 + ((Config.ofCompiler p).K0 : ℝ))))) +
      (((Config.ofCompiler p).m + (Config.ofCompiler p).k + 1 : Nat) : ℝ) *
        ((2 : ℝ) ^ (4 * p.n))⁻¹ < 1 / 4
  linarith

end NuSeal.InnerMatrixScheme

#print axioms NuSeal.InnerMatrixScheme.ofCompiler_original_noise_budget_lt_quarter
#print axioms NuSeal.InnerMatrixScheme.ofCompiler_source_noise_budget_lt_quarter
